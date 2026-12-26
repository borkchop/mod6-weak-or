#!/usr/bin/env bash
# Run the four search lanes on all available CPU cores.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
SECONDS_PER_LANE="${1:-120}"
SEED_BASE="${2:-1}"
mkdir -p logs candidates
make engine
./cover_engine --self-test | tee logs/self_test_engine.log
python3 verify_covering.py --self-test | tee logs/self_test_verify.log

run_lane() {
  local lane="$1"
  local seed="$2"
  local out="candidates/lane${lane}_seed${seed}.txt"
  ./cover_engine --lane "$lane" --M 96 --seconds "$SECONDS_PER_LANE" --seed "$seed" --out "$out" \
    >"logs/lane${lane}_seed${seed}.log" 2>"logs/lane${lane}_seed${seed}.err"
}

# Four focused parallel lanes.
run_lane 1 "$SEED_BASE" &
run_lane 2 "$((SEED_BASE + 1))" &
run_lane 3 "$((SEED_BASE + 2))" &
run_lane 4 "$((SEED_BASE + 3))" &
wait

echo "=== lane results ==="
for f in logs/lane*_seed*.log; do
  echo "-- $f --"
  cat "$f"
done
