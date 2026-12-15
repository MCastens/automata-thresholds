#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh continuation/replay.sh original/lean
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
mkdir "$scratch/k4" "$scratch/capacity"
cp k4/*.lean k4/replay.sh "$scratch/k4"
cp capacity/*.lean capacity/replay.sh "$scratch/capacity"
sh "$scratch/k4/replay.sh"
sh "$scratch/capacity/replay.sh"
lean rank-counterexample/RankSeven.lean
lean conditional-transport/ShortPair.lean
lean conditional-transport/PairTransport.lean
