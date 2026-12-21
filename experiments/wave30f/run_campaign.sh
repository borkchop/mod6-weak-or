#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
make -j2

START=$(date +%s)
cap_left() {
  local now elapsed left
  now=$(date +%s)
  elapsed=$((now - START))
  left=$((18 * 60 - elapsed))
  if (( left <= 0 )); then
    echo "TOTAL_CAP_EXCEEDED elapsed=${elapsed}s"
    exit 3
  fi
  if (( left > 180 )); then
    echo 180
  else
    echo "$left"
  fi
}

run_step() {
  local name="$1"; shift
  local t
  t=$(cap_left)
  echo "=== ${name} timeout=${t}s ==="
  timeout --signal=TERM --kill-after=5 "$t" "$@"
}

run_step calibrate ./search calibrate 170
run_step attack_d3 ./search attack_d3 170
run_step attack_d3b ./search attack_d3b 170
run_step attack_d4 ./search attack_d4 170
run_step verify ./verify

END=$(date +%s)
echo "CAMPAIGN_SECONDS $((END - START))"
if (( END - START > 18 * 60 )); then
  echo "TOTAL_CAP_EXCEEDED"
  exit 3
fi
echo "CAMPAIGN_OK"
