#!/bin/sh
set -eu

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ] || { [ "$#" -eq 2 ] && [ "$2" != "--extensions-only" ]; }; then
    echo "Usage: sh replay.sh /path/to/Proof_and_Replication/lean [--extensions-only]" >&2
    exit 2
fi

original=$(cd "$1" && pwd)
cd "$(dirname "$0")"
lean --version
case "$(lean --version)" in
    "Lean (version 4.19.0,"*) ;;
    *) echo "Lean 4.19.0 is required for this replay." >&2; exit 2 ;;
esac

if [ "$#" -eq 1 ]; then
    (
        cd "$original"
        lake build
        sh check/replay.sh
    )
fi

objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT HUP INT TERM
export LEAN_PATH="$objects:$original/.lake/build/lib/lean"

sources='
    Cover.lean
    Return.lean
    FiniteOrbit.lean
    Gap.lean
    GapDFA.lean
    RecurrenceBounds.lean
    Fold/Fold.lean
    Fold/Specification.lean
    Fold/PhaseSemantics.lean
    Fold/ArchivedExamples.lean
    Multi/Multi.lean
    Multi/Projection.lean
    Multi/PeriodicPhase.lean
    Odd/Anchor.lean
    Odd/Odd.lean
    Odd/Assembly.lean
    Odd/Gateway.lean
    Odd/CycleWitness.lean
    Odd/Canonical.lean
    Torus/Period.lean
    Torus/Exact.lean
    Torus/Connectivity.lean
    Torus/Family.lean
    Torus/Fibers.lean
    Torus/DFA.lean
'
for source in $sources
do
    module=$(basename "$source" .lean)
    echo "Checking $source"
    lean -o "$objects/$module.olean" "$source"
done
