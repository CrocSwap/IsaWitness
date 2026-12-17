#!/bin/sh
# D2303/D2305 witness generator: regenerate every generated module and witness row.
# usage: tools/witgen/regen.sh [--check]   (--check: fail if a generated file differs)
set -eu
G=$(cd "$(dirname "$0")" && pwd); R=$(cd "$G/../.." && pwd); X=$R/IsaWitness/Release/Export
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# (the generated-state families SynLdr1 .. SynStpOff come with pipeline/linecert2)
# W specs with no generated state (a family over a registered instance, e.g. `nextAt`)
for w in NextAtW; do
  python3 "$G/emit.py" "$G/ldstu.tpl.json" "$G/specs/$w.json" "$T/$w.lean" > "$T/$w.rows"
  dst=$X/D2049/$w.lean
  if [ "${1:-}" = --check ]; then cmp -s "$T/$w.lean" "$dst" || { echo "STALE $dst"; exit 1; }
  else cp "$T/$w.lean" "$dst"; fi
  while IFS= read -r row; do
    grep -qxF "$row" "$R/tools/d2049-witnesses.tsv" || { echo "MISSING ROW $row"
      echo "($R/tools/d2049-witnesses.tsv)"; exit 1; }
  done < "$T/$w.rows"
done
echo "witgen: up to date"
