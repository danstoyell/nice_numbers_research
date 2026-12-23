#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Use with lake env bash build-serial.sh after preparing the sources and fetching the Mathlib cache.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
obj=$(mktemp -d "$PWD/.proof-rebuild.XXXXXXXX")
printf 'Building in %s\n' "$obj"
export LEAN_PATH="$obj:${LEAN_PATH:-}"
lean --version
while read -r unit; do
  file=${unit//.//}
  mkdir -p "$obj/$(dirname "$file")"
  printf 'Checking %s\n' "$unit"
  lean -o "$obj/$file.olean" "$file.lean"
done < modules.txt
lean --run Batch.lean modules.txt
