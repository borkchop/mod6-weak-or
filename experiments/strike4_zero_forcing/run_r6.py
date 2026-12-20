#!/usr/bin/env python3
"""Origin degree and partner bracket for Dickson rank 6. alarm(180)."""
from __future__ import annotations

import json
import signal
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import families  # noqa: E402
import run_strike4 as R  # noqa: E402

signal.alarm(180)


def main() -> int:
    n, zeros = families.dickson_zeros(6)
    rec = R.record("dickson_r6", n, zeros)
    art = HERE / "artifacts"
    art.mkdir(exist_ok=True)
    cert_path = art / "certificates.json"
    data = json.loads(cert_path.read_text()) if cert_path.exists() else {"records": []}
    data["records"] = [r for r in data["records"] if r["name"] != "dickson_r6"] + [rec]
    cert_path.write_text(json.dumps(data))
    # append table row
    tsv = HERE / "results.tsv"
    lines = tsv.read_text().splitlines() if tsv.exists() else [
        "name\tN\tsize\to\tcoord_cube\td3_lo\td3_hi\tstatus"
    ]
    lines = [ln for ln in lines if not ln.startswith("dickson_r6\t")]
    lines.append(
        f"{rec['name']}\t{rec['N']}\t{rec['size']}\t{rec['o']}\t{rec['coord_cube']}\t"
        f"{rec['d3_lo']}\t{rec['d3_hi']}\t{rec['d3_status']}"
    )
    tsv.write_text("\n".join(lines) + "\n")
    print("UPDATED", rec["name"], rec["o"], rec["d3_lo"], rec["d3_hi"], rec["d3_status"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
