#!/usr/bin/env bash
set -euo pipefail

TMP="$(mktemp)"
trap 'rm -f "$TMP"' EXIT

echo "=== Building EvenPowerMurmurations ==="
lake build EvenPowerMurmurations

echo "=== Checking axioms in AxiomsEven.lean ==="
lake env lean AxiomsEven.lean | tee "$TMP"
COUNT="$(grep -c "depends on axioms:" "$TMP")"
echo "Verified declarations: $COUNT"

if grep -En "sorryAx|error:" "$TMP"; then
  echo "FAILED: non-standard axiom or error detected"
  exit 1
fi
if [ "$COUNT" -ne 77 ]; then
  echo "FAILED: expected 77 declarations, got $COUNT"
  exit 1
fi

echo "=== Running supplementary Python checks ==="
python3 numerics/verify_even_j_extra.py

echo "=== All checks passed ==="
