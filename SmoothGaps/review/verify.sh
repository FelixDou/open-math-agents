#!/usr/bin/env bash
# Run from the Lean 4.33.1 project with lake env bash /path/to/review/verify.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lean --version
lean --version | grep -Fq 'version 4.33.1,'
if command -v sha256sum >/dev/null; then
    sha256sum -c "$here/inputs.sha256"
else
    shasum -a 256 -c "$here/inputs.sha256"
fi

# Compare the arithmetic argument, then compile the original submission unchanged.
mkdir -p .lake
out="$(mktemp -d "$PWD/.lake/review.XXXXXXXX")"
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
sed -n '/^open Filter /,/^theorem geometry : /{ /^theorem geometry : /!p; }' \
    upstream/Simultaneous.lean > "$out/original.txt"
sed -n '/^open Filter /,/^theorem published : /{ /^theorem published : /!p; }' \
    "$here/Submitted.lean" > "$out/review.txt"
test -s "$out/original.txt"
cmp "$out/original.txt" "$out/review.txt"
echo 'Arithmetic proof matches the published source.'
cp upstream/OMAStatements/S_mo_468790.lean "$out/OMAStatements/"
cp lts/reductions/mo-468790.R3.lean "$out/OMAReductions/R_mo_468790_R3.lean"
cp lts/proofs/mo-468790.R3.H2.lean "$out/GeometryH2.lean"
cp upstream/PrimeLogs.lean "$here/Submitted.lean" "$out/"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for m in OMAStatements/S_mo_468790 OMAReductions/R_mo_468790_R3 GeometryH2 PrimeLogs Submitted; do
    echo "Checking $m"
    lean -j2 -R "$out" -o "$out/$m.olean" "$out/$m.lean"
done
lean -j2 --run "$here/Audit.lean"
echo 'Verified the full theorem with both files from PR 307701.'
