#!/bin/sh
# Print the scratch directory containing a patched copy of the V2 sources.
set -eu

research=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
source_dir=$(dirname -- "$research")
work=$(mktemp -d "${TMPDIR:-/tmp}/markov-v2-experiment.XXXXXX")
trap 'rm -rf -- "$work"' 0

mkdir "$work/Markov_interior"
for file in FORMAT.md interval.hpp kernel.cpp prepare.py verify.py verify_intervals.py; do
    cp "$source_dir/$file" "$work/Markov_interior/"
done
patch -f -s -p1 -d "$work" < "$research/periodic_anchor_d56.patch" >&2

trap - 0
printf '%s\n' "$work"
