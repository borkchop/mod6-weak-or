"""Summarize anneal logs: per run, restart-best distribution and dual-certificate statistics.
usage: python3 summarize.py runs/main37/*.txt"""
import re
import statistics as st
import sys

for fn in sys.argv[1:]:
    txt = open(fn).read()
    rs = re.findall(r"restart done: best ([\d.]+) \(cur (?:U -?\d+ )?drops (\d+) rank (\d+) rows (\d+) mincert (-?\d+) avgcert ([\d.]+) dens ([\d.]+) \|b\|=(\d+) deg4avg=([\d.]+) core=(\d+)", txt)
    end = re.search(r"ANNEAL-END.*", txt)
    hdr = re.search(r"q-columns=(\d+)", txt)
    if not rs:
        print(fn, "(no restarts)", end.group(0) if end else "")
        continue
    best = [float(r[0]) for r in rs]
    mc = [int(r[4]) for r in rs if int(r[4]) > 0]
    small = [m for m in mc if m < 100]
    cores = max(int(r[9]) for r in rs)
    degs = sorted({float(r[8]) for r in rs})
    fr = [int(r[1]) / max(1, int(r[3]) - int(r[2])) for r in rs if int(r[2]) > 0]
    U = re.findall(r"cur U (-?\d+)", txt)
    print(f"{fn}: q-cols={hdr.group(1) if hdr else '?'} restarts={len(rs)} best={min(best):.0f} median={st.median(best):.0f} "
          f"max={max(best):.0f} | final-state mincert: min={min(mc) if mc else '-'} median={st.median(mc) if mc else '-'} "
          f"(#<100: {len(small)}/{len(mc)}) | core<= {cores} | deg4avg in {degs[0]}..{degs[-1]}"
          + (f" | drops/(rows-rank) min={min(fr):.3f} median={st.median(fr):.3f}" if fr else "")
          + (f" | final U: min={min(map(int, U))} #U=0: {sum(1 for u in U if int(u) == 0)}/{len(U)}" if U else ""))
    if end:
        print("   ", end.group(0))
