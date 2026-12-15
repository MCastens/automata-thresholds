#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for m in Path Lower Exact Upper; do
 echo "$m"
 lean -o "$m.olean" "$m.lean"
done
printf 'import Upper\n#print Gap.Exact\n#check Gap.K4\n#print axioms Gap.K4\n#print axioms Gap.closed\n' > Verify.lean
lean Verify.lean
rm Verify.lean
