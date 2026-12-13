#!/bin/bash
# ct-1 Forms branch build against lane-c's Base draft oleans: one module at a time, solo. Usage: fbld.sh MOD...
~/fleet/sprint/rewrite/ct1/blackout.sh || exit 3
W=${FW:-$HOME/fleet/rw/IsaWitness-forms}; B=${FB:-$HOME/fleet/sprint/rewrite/ct1/fbuild}; mkdir -p $B
export LEAN_PATH=$B:/tmp/ct1_model
L=~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
for M in "$@"; do
  C=$(~/fleet/sprint/rewrite/ct1/idlecore.sh); F=$W/${M//.//}.lean; O=$B/${M//.//}; mkdir -p $(dirname $O)
  taskset -c $C bash -c "ulimit -t 50; LEAN_NUM_THREADS=1 timeout 55 /usr/bin/time -f \"core $C A725 $M cpu %U+%S s rss %M\" $L --root=$W -o $O.olean -i $O.ilean $F" 2>&1
done
