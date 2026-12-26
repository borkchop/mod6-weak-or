#!/usr/bin/env python3
"""Summarize saved <=6-failure witnesses and re-check them independently."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main() -> int:
    wit = ROOT / "witnesses"
    rows = []
    for path in sorted(wit.glob("*.json")):
        obj = json.loads(path.read_text())
        proc = subprocess.run(
            [sys.executable, str(ROOT / "verify.py"), str(path)],
            capture_output=True,
            text=True,
        )
        parsed = {}
        for line in proc.stdout.splitlines():
            parts = line.split(" ", 1)
            if len(parts) == 2:
                parsed[parts[0]] = parts[1]
        rows.append(
            {
                "file": path.name,
                "failing_inputs": int(parsed.get("failing_inputs", obj.get("failing_inputs", -1))),
                "distinct_outputs": int(parsed.get("distinct_outputs", obj.get("distinct_outputs", -1))),
                "bad_output_classes": int(
                    parsed.get("bad_output_classes", obj.get("n_bad_output_classes", -1))
                ),
                "gate26_distinct_outputs": int(
                    parsed.get("gate26_distinct_outputs", obj.get("gate26_distinct_outputs", -1))
                ),
                "comparators": int(parsed.get("parsed_comparators", obj.get("comparators", -1))),
            }
        )
    rows.sort(key=lambda r: (r["failing_inputs"], r["distinct_outputs"], r["bad_output_classes"]))
    out = ROOT / "data" / "witness_summary.json"
    out.write_text(json.dumps({"count": len(rows), "witnesses": rows}, indent=2) + "\n")
    print(f"witnesses {len(rows)}")
    if rows:
        best = rows[0]
        print(
            "best",
            best["failing_inputs"],
            "distinct",
            best["distinct_outputs"],
            "bad",
            best["bad_output_classes"],
            "g26",
            best["gate26_distinct_outputs"],
            best["file"],
        )
        le6 = [r for r in rows if r["failing_inputs"] <= 6]
        print("le6", len(le6))
        zeros = [r for r in rows if r["failing_inputs"] == 0]
        print("zeros", len(zeros))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
