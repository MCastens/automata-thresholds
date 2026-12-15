#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for f in Capacity Cliques Large;do
 lean -o "$f.olean" "$f.lean"
done
