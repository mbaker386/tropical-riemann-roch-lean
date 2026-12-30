#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
test -f .lake/build/lib/lean/TropicalRR.olean
lake env lean test/Smoke.lean
lake env lean test/Applications.lean
lake env lean test/Axioms.lean
