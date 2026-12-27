#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test ! -e lean/.lake
test ! -e build-record
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
mkdir build-record
r=build-record
sha256sum --strict -c SHA256SUMS > "$r/files.log"
root=$PWD
r=$root/build-record
cd lean
{ lean --version; lake --version; python3 -V; } | tee "$r/toolchain.log"
python3 -IB ../scripts/audit.py "$r/recomputed.txt"
cmp Audit.lean "$r/recomputed.txt"
lake build > "$r/lake.log" 2>&1
tail -1 "$r/lake.log"
if grep -Ei 'warning:|error:' "$r/lake.log"; then exit 1; fi
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lean -j1 -DwarningAsError=true -o "$LEAN_PATH/Audit.olean" Audit.lean > "$r/types.log" 2>&1
python3 -IB ../scripts/check.py "$r/types.log" | tee "$r/check.log"
lean -j1 -DwarningAsError=true -o "$LEAN_PATH/Claim.olean" Claim.lean > "$r/claim.log" 2>&1
echo 'Claim.lean compiled' >> "$r/claim.log"
for m in $(awk '/^import /{print $2}' P32.lean) P32 Claim Audit; do
  test -s "$LEAN_PATH/$m.olean"
  leanchecker -v "$m" > "$r/$m.kernel" 2>&1
  grep -Fx "replaying $m" "$r/$m.kernel"
  echo "$m exit=0" >> "$r/kernel.log"
done
cd "$root"
bash tests/verify.sh > "$r/test.log" 2>&1
tail -1 "$r/test.log"
sha256sum --strict -c SHA256SUMS | cmp - "$r/files.log"
(cd "$r" && sha256sum *.kernel *.log recomputed.txt > RECORD.sha256)
if test -e evidence/types.log; then
  (cd evidence && sha256sum --strict -c RECORD.sha256 > /dev/null)
  cmp evidence/types.log "$r/types.log"
  cmp evidence/kernel.log "$r/kernel.log"
fi
echo 'Verification complete'
