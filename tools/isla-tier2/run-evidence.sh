#!/bin/bash
# R3b evidence run, both profiles. Env: ISLA_TIER2_WORK (isla build + IR), ISLA_IR, Z3_DIR, LEAN_MODEL_LIB, LEAN_BIN,
# DEFS (the model's register Defs.lean). Usage: run-evidence.sh OUTDIR   (OUTDIR gets profileA/ profileB/)
# CPU: every Lean process runs under ulimit -t 45 (gb10 enforcer: 60 s); Isla runs 4 workers (D480).
set -u
T=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd); cd "$O"
Z=$Z3_DIR/z3; S=$(date +%s); st() { echo "$1 t=$(( $(date +%s)-S ))s" | tee -a run.log; }
lean1() { ( ulimit -t 45; LEAN_PATH=$LEAN_MODEL_LIB timeout 60 nice -n 19 ${LEAN_BIN:-lean} --run "$@" ); }
python3 "$T/gen_runner.py" "$DEFS" RunnerA.lean "$T/config/armv9p4-7d05816.toml" InitDiff.lean > /dev/null
python3 "$T/gen_runner.py" "$DEFS" RunnerB.lean none > /dev/null
lean1 InitDiff.lean > initdiff.txt; python3 "$T/mk_profile_b.py" "$T/config/armv9p4-7d05816.toml" initdiff.txt armv9p4-lean-init.toml
RUNNER=$O/RunnerA.lean "$T/run_lean_all.sh" "$T/../../evidence/isla-tier2/cand.txt" cand.lean.jsonl 800 4; st lean-cand
python3 - <<PY
import json
inv = json.load(open("$T/../../evidence/isla-tier2/instruction-inventory.json"))["forms"]; ok = {}
for l in open("cand.lean.jsonl"):
    d = json.loads(l)
    if "id" in d and d.get("outcome") == "ok":
        i, k = d["id"].split(".c"); ok.setdefault(int(i), int(k))
json.dump({f["decode_root"]: ok.get(i, 0) for i, f in enumerate(inv)}, open("choice.json", "w"), indent=0, sort_keys=True)
PY
python3 "$T/gen_cases.py" "$T/../../evidence/isla-tier2/instruction-inventory.json" final choice.json cases771.txt
for P in A B; do
  mkdir -p profile$P; cd profile$P
  CFG=$T/config/armv9p4-7d05816.toml; [ $P = B ] && CFG=$O/armv9p4-lean-init.toml
  RUNNER=$O/Runner$P.lean "$T/run_lean_all.sh" ../cases771.txt lean.jsonl 800 4; st lean-$P
  ISLA_CONFIG=$CFG python3 "$T/isla/run_isla_all.py" ../cases771.txt drv isla.jsonl 50 4 120 > drv.log 2>&1; st isla-$P
  python3 "$T/compare.py" lean.jsonl isla.jsonl cmp.json > cmp.txt
  C29_ISLA=isla.jsonl python3 "$T/c29.py" cmp.json lean.jsonl drv "$Z" c29.jsonl
  python3 -c "import json; [print(r['id']) for r in json.load(open('cmp.json'))['rows'] if r['class']=='partial:multipath']" > mp.ids
  grep -F -f <(sed "s/$/ /" mp.ids) ../cases771.txt > mp.cases; mkdir -p mpforce
  for c in 000 001 010 011 100 101 110 111; do lean1 "$O/Runner$P.lean" mp.cases force "1680=${c:0:1},1679=${c:1:1},2887=${c:2:1}" > mpforce/force-$c.jsonl; done
  python3 "$T/c29mp.py" mp.ids mp.cases mpforce drv "$Z" c29mp.jsonl
  python3 -c "import json; [print(json.loads(l)['id']) for l in open('c29.jsonl') if json.loads(l)['c29']=='c29-open']" > unk.ids
  grep -F -f <(sed "s/$/ /" unk.ids) ../cases771.txt > unk.cases; mkdir -p unkforce
  for V in 0 1311768467463790320 18446744073709551615; do lean1 "$O/Runner$P.lean" unk.cases force 6=$V > unkforce/unk-$V.jsonl; done
  python3 "$T/c29unk.py" c29.jsonl isla.jsonl drv unkforce c29unk.jsonl
  echo "$P $(head -1 cmp.txt)" | tee -a ../run.log
  python3 -c "
import json, collections
for f in ('c29.jsonl', 'c29mp.jsonl', 'c29unk.jsonl'): print('$P', f, dict(collections.Counter(json.loads(l)['c29'] for l in open(f))))" | tee -a ../run.log
  cd "$O"; st done-$P
done
