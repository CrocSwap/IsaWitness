#!/bin/sh
# D2303/D2305 witness generator: regenerate every generated module and witness row.
# usage: tools/witgen/regen.sh [--check]   (--check: fail if a generated file differs)
set -eu
G=$(cd "$(dirname "$0")" && pwd); R=$(cd "$G/../.." && pwd); X=$R/IsaWitness/Release/Export
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for s in SynLdr1 SynStr1 SynLdrSp SynStrSp SynLdpPost SynLdpPostSp SynLdpSp SynStpPre SynStpPreX \
    SynStpOff SynLdrReg SynStrReg SynLdur SynStur SynLdurU SynLdurSp SynStrRegN SynLdrRegU SynLdrImmPre SynLdrImmPost SynStrImmPre SynStrImmPost SynLdrPostSp SynStrPreSp SynLdr32; do
  python3 "$G/gen_state.py" "$X" "$G/specs/$s.json" "$T" > /dev/null
  python3 "$G/gen_arm.py" "$X" "$G/specs/$s.json" "$T" > /dev/null
  python3 - "$G/specs/${s}W.json" "$T/${s}Arm.emit.json" "$T/${s}W.spec.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
for fam in ("loadSingle", "storeSingle", "load", "store", "loadB", "storeB", "view", "viewB", "viewW", "viewBW",
            "ldpPost", "ldpB", "stpPre", "stpOff", "rrT"):
    if isinstance(s.get(fam), str):
        s[fam] = json.load(open(sys.argv[2]))
for fam in ("viewN", "viewBN"):  # instance lists: each instance over the arm's placeholders
    if isinstance(s.get(fam), list):
        s[fam] = [dict(json.load(open(sys.argv[2])), **i) for i in s[fam]]
json.dump(s, open(sys.argv[3], "w"))
PY
  python3 "$G/emit.py" "$G/ldstu.tpl.json" "$T/${s}W.spec.json" "$T/${s}W.lean" > "$T/${s}W.rows"
  python3 "$G/fixb.py" "$T" "$s" "${s}Arm" "$T/${s}W.lean"   # C17 fix B
  pairs=""
  if grep -q '"single"[[:space:]]*:' "$G/specs/$s.json"; then
    mods="$s ${s}Arm"
    for f in "${s}Sys" "${s}Start"; do
      [ ! -e "$X/$f.lean" ] || { echo "OBSOLETE $f"; exit 1; }
    done
  else
    mods="$s ${s}Sys ${s}Start ${s}Arm"
  fi
  for f in $mods; do
    mv "$T/$f.lean" "$T/$f.out"
    pairs="$pairs $f:$X/$f.lean"
  done
  for p in $pairs; do
    f=${p%%:*}; dst=${p#*:}
    if [ "${1:-}" = --check ]; then cmp -s "$T/$f.out" "$dst" || { echo "STALE $dst"; exit 1; }
    else cp "$T/$f.out" "$dst"; fi
  done
  dst=$X/D2049/${s}W.lean
  if [ "${1:-}" = --check ]; then cmp -s "$T/${s}W.lean" "$dst" || { echo "STALE $dst"; exit 1; }
  else cp "$T/${s}W.lean" "$dst"; fi
  # coverage specs (reviewer-2, D2157): the other branch of a claim, rows in d2049-coverage.tsv
  reg=$R/tools/d2049-witnesses.tsv
  grep -q '"coverage": true' "$G/specs/${s}W.json" && reg=$R/tools/d2049-coverage.tsv
  while IFS= read -r row; do
    case "$row" in   # instance rows past a family's first are coverage rows (emit.py COV)
      "COV	"*) row=${row#COV	}; r=$R/tools/d2049-coverage.tsv ;;
      *) r=$reg ;;
    esac
    grep -qxF "$row" "$r" || { echo "MISSING ROW $row"; echo "($r)"; exit 1; }
  done < "$T/${s}W.rows"
done
# W specs with no generated state (a family over a registered instance, e.g. `nextAt`)
for w in NextAtW PairW HeapW; do
  python3 "$G/emit.py" "$G/ldstu.tpl.json" "$G/specs/$w.json" "$T/$w.lean" > "$T/$w.rows"
  dst=$X/D2049/$w.lean
  if [ "${1:-}" = --check ]; then cmp -s "$T/$w.lean" "$dst" || { echo "STALE $dst"; exit 1; }
  else cp "$T/$w.lean" "$dst"; fi
  while IFS= read -r row; do
    grep -qxF "$row" "$R/tools/d2049-witnesses.tsv" || { echo "MISSING ROW $row"
      echo "($R/tools/d2049-witnesses.tsv)"; exit 1; }
  done < "$T/$w.rows"
done
# generated states with no W kit (their witnesses are hand-written kits: D2376 V2d-FU1 `SynLdpX`)
for s in SynLdpX SynLdpA; do
  python3 "$G/gen_state.py" "$X" "$G/specs/$s.json" "$T" > /dev/null
  python3 "$G/gen_arm.py" "$X" "$G/specs/$s.json" "$T" > /dev/null
  : > "$T/${s}W.lean"
  python3 "$G/fixb.py" "$T" "$s" "${s}Arm" "$T/${s}W.lean"   # C17 fix B (no W module)
  for f in $s ${s}Sys ${s}Start ${s}Arm; do
    dst=$X/$f.lean
    if [ "${1:-}" = --check ]; then cmp -s "$T/$f.lean" "$dst" || { echo "STALE $dst"; exit 1; }
    else cp "$T/$f.lean" "$dst"; fi
  done
done
echo "witgen: up to date"
