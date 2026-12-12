r"""C29 for UNKNOWN exception-state registers (partial:symbolic whose only symbolic fields are ESR/ELR/FAR/SPSR).
Isla: the register's last write is a free variable declared by __UNKNOWN_bits (prelude.sail 338) that no assert or
other definition mentions, so every value is allowed and the register equals the choice. Lean: the same Sail draws
__UNKNOWN_bits at occLabel site 6; forcing that site to V must give the register = V (checked at 3 values), with
every other field equal to Isla. Usage: c29unk.py CMP.json ISLA.jsonl DRVDIR FORCEDIR OUT.jsonl
FORCEDIR holds unk-<V>.jsonl Lean runs with `force 6=<V>`."""
import json, re, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare import diffs, load
c29f, islaf, drv, fdir, outf = sys.argv[1:6]
VALS = [0, 0x123456789ABCDEF0, (1 << 64) - 1]
I = load(islaf); F = {v: load(os.path.join(fdir, f"unk-{v}.jsonl")) for v in VALS}
rows = [json.loads(l) for l in open(c29f) if json.loads(l)["c29"] == "c29-open"]
batches = {}
for f in glob.glob(os.path.join(drv, "**", "cases.txt"), recursive=True):
    for i, l in enumerate(x for x in open(f) if x.strip()): batches[l.split()[0]] = (os.path.dirname(f), i)
out = open(outf, "w")
for r in rows:
    cid = r["id"]; d, idx = batches[cid]; isla = I[cid]
    symregs = [k for k, v in r["regs"].items() if v != "unsat"]
    proved = [k for k, v in r["regs"].items() if v == "unsat"]
    raw = open(os.path.join(d, "w", "trace.log")).read()
    ok, notes = True, []
    for t in [x for x in re.split(r"(?m)^(?=\(trace\b)", raw) if x.startswith("(trace")]:
        seg = re.split(r"\(write-reg \|sharedisa_case\| nil #x[0-9a-f]{8}\)", t)[1:][idx]
        for reg in symregs:
            ws = re.findall(r"\(write-reg \|" + reg + r"\| nil (v\d+)\)", seg)
            if not ws: ok = False; notes.append(f"{reg} no var write"); continue
            v = ws[-1]
            decl = re.search(r"\(declare-const " + v + r" \(_ BitVec 64\)\) ; src/prelude\.sail 338:", t)
            uses = len(re.findall(r"\b" + v + r"\b", t))
            if not decl or uses != 2: ok = False; notes.append(f"{reg} {v} decl={bool(decl)} uses={uses}")
    for V in VALS:
        L = F[V].get(cid)
        if L is None or L["outcome"] != isla["outcome"]: ok = False; notes.append(f"V={V:#x} outcome"); continue
        for reg in symregs:
            if int(L["sys"][reg][0], 16) != V: ok = False; notes.append(f"V={V:#x} {reg}={L['sys'][reg][0]}")
        other = [f for f in diffs(L, isla) if f not in symregs + proved]
        if other: ok = False; notes.append(f"V={V:#x} other {other}")
    out.write(json.dumps({"id": cid, "c29": "c29-match" if ok else "c29-mismatch", "unknown_regs": symregs, "z3_proved": proved, "notes": notes}) + "\n")
