#!/bin/bash
# Wave 52A search driver. Logs under logs/.
set -u
cd "$(dirname "$0")"
mkdir -p logs data witnesses
make_engine() { gcc -O3 -march=native -o engine engine.c -lm; }
make_engine

run_logged() {
  local name="$1"; shift
  echo "[$(date -u +%H:%M:%S)] START $name $*" | tee -a logs/driver.log
  "$@" > "logs/${name}.log" 2>&1
  echo "[$(date -u +%H:%M:%S)] END $name exit=$?" | tee -a logs/driver.log
}

cmd="${1:-}"
case "$cmd" in
  families)
    python3 structured.py 1
    python3 screen_families.py "${2:-18}" "${3:-1.2}" "${4:-0}"
    ;;
  n11)
    # four local-search flavours; caller should launch in parallel
    seed="${2:-1}"
    secs="${3:-180}"
    ./engine fsolve 11 2 "$seed" "$secs" 4
    ;;
  n11joint)
    ./engine joint 11 2 "${2:-1}" "${3:-180}" 4 1
    ;;
  n11hfirst)
    ./engine hfirst 11 2 "${2:-1}" "${3:-180}" 4
    ;;
  n14)
    ./engine joint 14 3 "${2:-1}" "${3:-180}" 4 1
    ;;
  n14hfirst)
    ./engine hfirst 14 3 "${2:-1}" "${3:-180}" 4
    ;;
  n17)
    ./engine joint 17 4 "${2:-1}" "${3:-180}" 4 1
    ;;
  n17hfirst)
    ./engine hfirst 17 4 "${2:-1}" "${3:-180}" 4
    ;;
  sat11)
    python3 sat_cell.py 11 2 --time "${2:-600}" --rankmin 4 --notsupp --out witnesses/sat_N11.json
    ;;
  *)
    echo "usage: $0 families|n11|n11joint|n11hfirst|n14|n14hfirst|n17|n17hfirst|sat11"
    exit 1
    ;;
esac
