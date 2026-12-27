#!/bin/bash
# Run from the delivered directory. No network or generated cache is needed.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if test -f EVIDENCE.sha256; then sha256sum -c EVIDENCE.sha256; fi
python3 -IB reference.py | cmp - reference.log
python3 -IB compare.py 5 | cmp - compare.log
python3 -IB audit.py | cmp - audit.log
python3 -IB dependency_check.py | cmp - dependencies.log
python3 -IB static_check.py 7 | cmp - static.log
echo 'definition, sample, mutation, dependency and static-section checks OK'
python3 -IB replay.py 5
python3 -IB regression.py
python3 -IB replay.py 6
echo 'verification OK'
