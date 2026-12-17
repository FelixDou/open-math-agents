#!/usr/bin/env bash
# From the prepared Lean 4.33.1 directory, run lake env bash /path/to/h1/verify.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lean --version
lean --version | grep -Fq 'version 4.33.1,'
if command -v sha256sum >/dev/null; then
    sha256sum -c "$here/inputs.sha256"
else
    shasum -a 256 -c "$here/inputs.sha256"
fi
mkdir -p .lake
out="$(mktemp -d "$PWD/.lake/check-h1.XXXXXXXX")"
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
cp upstream/OMAStatements/S_mo_468790.lean "$out/OMAStatements/"
cp lts/reductions/mo-468790.R3.lean "$out/OMAReductions/R_mo_468790_R3.lean"
cp "$here/mo-468790.R3.H1.lean" "$out/ArithmeticH1.lean"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for module in OMAStatements/S_mo_468790 OMAReductions/R_mo_468790_R3 ArithmeticH1; do
    echo "Checking $module"
    lean -j2 -R "$out" -o "$out/$module.olean" "$out/$module.lean"
done
printf 'import ArithmeticH1\n#print axioms OMA.solution\n' > "$out/Check.lean"
lean -j2 -R "$out" "$out/Check.lean"
lean -j2 --run "$here/Replay.lean"
echo 'Verified the exact arithmetic step in a fresh kernel.'
