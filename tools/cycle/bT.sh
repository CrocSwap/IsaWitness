#!/bin/bash
# bT.sh ROOT...: in-tree TRIAL build. Compiles the import closure of ROOT modules from rwtrial/ (rewrite sources plus
# Cycle branch files) in topological order, on ONE idle core in 2-4, ulimit -t 50, 1 thread. LEAN_PATH = the vendored
# model oleans + tout only (no v10cold Std). Stops at the first failing module. Logs tout/<mod>.log.
cd ~/fleet/sprint/rewrite/cycle-probe
python3 -I ~/fleet/sprint/rewrite/cycle-probe/winok.py 180 || { echo "windows.tsv: not starting"; exit 1; }
avail=$(df -BG --output=avail ~ | tail -1 | tr -dc 0-9); [ "$avail" -lt 200 ] && { echo "under 200 GB free"; exit 1; }
busy=$(ps -eo psr=,pcpu= | awk '$2 > 40 {print $1}' | sort -u)
core=""; for c in 2 3 4; do echo "$busy" | grep -qx "$c" || { core=$c; break; }; done
[ -z "$core" ] && { echo "no idle core in 2-4"; exit 1; }
L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
MODEL=/home/doug/fleet/sprint/launch-1/v10cold/model/.lake/build/lib/lean
order=$(python3 -I - "$@" <<'EOF'
import re, os, sys
IMP = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", re.M)
done, out = set(), []
def visit(m):
    if m in done: return
    done.add(m)
    p = "rwtrial/" + m.replace(".", "/") + ".lean"
    if not os.path.exists(p): return
    for d in IMP.findall(open(p).read()): visit(d)
    out.append(m)
for r in sys.argv[1:]: visit(r)
print(" ".join(out))
EOF
)
for m in $order; do p=${m//.//}
  [ -f tout/$p.olean ] && [ tout/$p.olean -nt rwtrial/$p.lean ] && continue
  mkdir -p tout/$(dirname $p)
  taskset -c $core systemd-run --user --scope --quiet --slice=fleet.slice -p MemoryMax=12G bash -c \
    "ulimit -t 50; LEAN_PATH=$MODEL:$PWD/tout LEAN_NUM_THREADS=1 timeout 58 /usr/bin/time -f \"$m cpu %U+%S s wall %e rss %M core $core A725\" $L -R rwtrial -o tout/$p.olean rwtrial/$p.lean" > tout/$m.log 2>&1
  if grep -q "error" tout/$m.log || [ ! -f tout/$p.olean ]; then echo "FAIL $m"; grep -E "error" tout/$m.log | cut -c1-300 | head -25; exit 2; fi
  grep "cpu " tout/$m.log
done
echo "all ok"
