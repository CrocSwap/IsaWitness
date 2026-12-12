#!/bin/bash
# R3b Lean driver: chunks of N cases, each one interpreted Lean process under 45 s CPU (gb10 enforcer: 60 s).
# Usage: run_lean_all.sh CASES.txt OUT.jsonl [N] [P]
set -eu
C=$1; O=$2; N=${3:-800}; P=${4:-4}
LP=${LEAN_MODEL_LIB:?set LEAN_MODEL_LIB}
LN=${LEAN_BIN:-lean}
D=$(mktemp -d "$PWD/leanrun.XXXX"); split -l "$N" -d -a 3 "$C" "$D/c"
ls "$D"/c??? | xargs -P "$P" -I{} bash -c "ulimit -t 45; LEAN_PATH=$LP timeout 60 nice -n 19 $LN --run ${RUNNER:-$(dirname "$0")/lean/RunnerA.lean} {} > {}.out 2> {}.err || echo \"{\\\"chunk_failed\\\":\\\"{}\\\"}\" >> {}.out"
cat "$D"/c???.out > "$O"; grep -h chunk_failed "$D"/c???.out || true; rm -rf "$D"
