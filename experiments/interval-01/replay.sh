#!/bin/sh
# Feed the selected final mask to the stock verifier.
set -eu
cd "$(dirname "$0")/../../output/interval-01"
for key in "$@"; do
  case "$key" in trial1) input=original.dat;; trial2) input=table.dat;; control1) input=../../certificates/original.dat;; control2) input=../../certificates/table.dat;; *) exit 2;; esac
  case "$(grep '"status"' "$key.json")" in
    *passed*) ./kernel "$input" "$key-replay.json" "$key.json.alive.bin" >"$key-replay.log" 2>&1; cat "$key-replay.json";;
    *empty*) echo "$key is empty";;
    *) exit 2;;
  esac
done
