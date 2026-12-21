#!/usr/bin/env bash
# Wave 30D campaign. Each script is capped at 180s; the whole run at 18 minutes.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
START=$(date +%s)
CAP=1080

remaining() {
  local now elapsed
  now=$(date +%s)
  elapsed=$((now - START))
  echo $((CAP - elapsed))
}

run_capped() {
  local name="$1"
  shift
  local left slice
  left=$(remaining)
  if (( left <= 5 )); then
    echo "TOTAL_CAP skip $name"
    return 0
  fi
  slice=180
  if (( left < slice )); then
    slice=$left
  fi
  echo "RUN $name timeout=${slice}s remaining_total=${left}s"
  set +e
  timeout --signal=TERM --kill-after=5 "$slice" "$@"
  local rc=$?
  set -e
  if (( rc == 124 )); then
    echo "TIMEOUT $name"
  elif (( rc != 0 )); then
    echo "EXIT $name rc=$rc"
  fi
  return 0
}

g++ -O3 -march=native -fopenmp -o perturb_search perturb_search.cpp

run_capped perturb_search ./perturb_search --seconds 170 --workdir "$HERE" | tee perturb_search.log
run_capped sat_search python3 sat_search.py --seconds 170 --workdir "$HERE" | tee sat_search.log
run_capped standalone_verify python3 standalone_verify.py | tee verify.log

echo "CAMPAIGN_DONE elapsed=$(( $(date +%s) - START ))s"
