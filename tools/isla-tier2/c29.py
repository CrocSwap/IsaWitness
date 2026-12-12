r"""C29 discharge for partial:symbolic cases.
C29 (exceptions-register.md:56): a case matches iff, for every choice value, Lean (choice forced) equals Isla (same
choice forced), covering every value the spec allows. For a symbolic Isla register result v, Lean's oracle draws are
the all-zero choice; the case matches iff z3 proves  forall free vars (under Isla's path asserts): v = Lean value,
i.e. the query  asserts /\ v != lean  is UNSAT. SAT gives a witness (C29 mismatch); sorts outside BV/Bool give
c29-unsupported.  Usage: c29.py CMP.json LEAN.jsonl DRVDIR Z3 OUT.jsonl"""
import json, re, subprocess, sys, glob, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "isla"))
from bveval import sexp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare import diffs, load
ISLA = None
BOOLOPS = {"=", "not", "and", "or", "xor", "=>", "distinct", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"}
def sort_of(e, sorts):
    """SMT sort of an Isla term: 'Bool' or an int width; None if outside BV/Bool."""
    if isinstance(e, str):
        if e.startswith("#x"): return 4 * (len(e) - 2)
        if e.startswith("#b"): return len(e) - 2
        if e in ("true", "false"): return "Bool"
        return sorts.get(e)
    h = e[0]
    if h == "_" and len(e) == 3 and e[1].startswith("bv"): return int(e[2])
    if isinstance(h, list) and h[:1] == ["_"]:
        a = sort_of(e[1], sorts)
        if not isinstance(a, int) or a == "Bool": return None
        if h[1] == "extract": return int(h[2]) - int(h[3]) + 1
        if h[1] in ("zero_extend", "sign_extend"): return a + int(h[2])
        return None
    if h in BOOLOPS: return "Bool"
    if h == "ite": return sort_of(e[2], sorts) or sort_of(e[3], sorts)
    if h == "concat":
        ws = [sort_of(x, sorts) for x in e[1:]]
        return sum(ws) if all(isinstance(w, int) and w != "Bool" for w in ws) else None
    if isinstance(h, str) and h.startswith("bv"): return sort_of(e[1], sorts)
    return None
def smt_sort(s): return "Bool" if s == "Bool" else f"(_ BitVec {s})"
cmp_, leanf, drv, z3, outf = sys.argv[1:6]
L = {json.loads(l)["id"]: json.loads(l) for l in open(leanf) if l.startswith('{"id')}
rows = [r for r in json.load(open(cmp_))["rows"] if r["class"] == "partial:symbolic"]
DECL = re.compile(r'^\s*\((declare-const|define-const|assert) ?(v\d+)? ?(.*)\)\s*(;.*)?$')
batches = {}
for f in glob.glob(os.path.join(drv, "**", "cases.txt"), recursive=True):
    ids = [l.split()[0] for l in open(f) if l.strip()]
    for i in ids: batches[i] = (os.path.dirname(f), ids)
ISLA = load(os.environ["C29_ISLA"])
out = open(outf, "w"); cache = {}
for r in rows:
    cid = r["id"]; d, ids = batches[cid]; isla = ISLA[cid]
    regs = [x for x in r["why"].split(",") if re.fullmatch(r"R\d+", x)]
    if "SYSREG" in r["why"]: regs += [k for k, v in isla["sys"].items() if v == "?"]
    if any(x not in regs and x != "SYSREG" for x in r["why"].split(",")):
        out.write(json.dumps({"id": cid, "c29": "c29-unsupported", "why": r["why"]}) + "\n"); continue
    if d not in cache:
        t = open(os.path.join(d, "w", "trace.log")).read()
        t = [x for x in re.split(r"(?m)^(?=\(trace\b)", t) if x.startswith("(trace")][0]
        defs, asserts = {}, []
        for line in t.splitlines():
            m = DECL.match(line)
            if not m: continue
            k, v, body = m.group(1), m.group(2), m.group(3)
            if k == "assert": asserts.append(line.split(";")[0].strip())
            else: defs[v] = (k, body, line.split(";")[0].strip())
        cache = {d: (t, defs, asserts)}
    t, defs, asserts = cache[d]
    seg = re.split(r"\(write-reg \|sharedisa_case\| nil #x[0-9a-f]{8}\)", t)[1:][ids.index(cid)]
    other = [f for f in diffs(L[cid], isla) if f not in regs and f not in ("x" + x[1:] for x in regs if x.startswith("R"))]
    if other:
        out.write(json.dumps({"id": cid, "c29": "c29-mismatch", "regs": regs, "other": other}) + "\n"); continue
    verdicts = {}
    for reg in regs:
        ws = re.findall(r"\(write-reg \|" + reg + r"\| nil (?:\(_ struct \(\|bits\| )?(v\d+)", seg)
        if not ws: verdicts[reg] = "no-var-write"; continue
        tv = ws[-1]
        cone, todo, used = {tv}, [tv], []
        def grow(vs):
            for x in vs:
                if x not in cone and x in defs: cone.add(x); todo.append(x)
        while todo:
            x = todo.pop(); grow(re.findall(r"v\d+", defs[x][1]))
            for a in asserts:
                if a not in used and set(re.findall(r"v\d+", a)) & cone:
                    used.append(a); grow(re.findall(r"v\d+", a))
        sorts, lines, bad = {}, [], None
        for x in sorted(cone, key=lambda s: int(s[1:])):
            k, body, raw = defs[x]
            if k == "declare-const":
                m = re.fullmatch(r"\(_ BitVec (\d+)\)|Bool", body.strip())
                if not m: bad = x; break
                sorts[x] = int(m.group(1)) if m.group(1) else "Bool"; lines.append(raw)
            else:
                st = sort_of(sexp(body), sorts)
                if st is None: bad = x; break
                sorts[x] = st; lines.append(f"(define-fun {x} () {smt_sort(st)} {body})")
        if bad: verdicts[reg] = "unsupported-sort"; continue
        lv = int(L[cid]["x"][int(reg[1:])], 16) if reg.startswith("R") else int(L[cid]["sys"][reg][0], 16)
        q = "\n".join(lines + used + [f"(assert (not (= {tv} (_ bv{lv} {sorts[tv]}))))", "(check-sat)"]) + "\n"
        p = subprocess.run([z3, "-in", "-T:60"], input=q, capture_output=True, text=True)
        verdicts[reg] = p.stdout.split("\n")[0].strip() or "error:" + p.stderr[:60]
    v = "c29-match" if all(x == "unsat" for x in verdicts.values()) else "c29-open"
    out.write(json.dumps({"id": cid, "c29": v, "regs": verdicts}) + "\n")
