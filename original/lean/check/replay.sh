#!/bin/sh
set -eu
export LEAN_NUM_THREADS=2
ls ./*.lean | sed -e 's#^./##' -e 's/\.lean$//' | xargs -P 3 -n 1 sh -c 'lake env lean --run check/Replay.lean "$1"' check
