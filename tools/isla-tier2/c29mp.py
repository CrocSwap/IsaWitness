r"""C29 forcing for exclusive-monitor choice cases (multipath, or symbolic through a splice choice).
Choice points (the same three on both sides):
  Isla: free vars declared at sharedisa_isla_splice.sail 30: (local pass), 35: (global pass), 39: (status)
  Lean: undefined draws at occLabel sites 1680 (IsExclusiveLocal), 1679 (IsExclusiveGlobal), 2887 (ExclusiveMonitorsStatus)
For every assignment of the three (8 combos): Lean runs with those sites forced; on the Isla side every path whose
asserts are satisfiable under the assignment must equal that Lean run (outcome, pc, sp, nzcv concrete; each of
X0..X30 and each memory write proved equal by z3 under path asserts + assignment). At least one Isla path must be
feasible per combo. Usage: c29mp.py IDS.txt CASES.txt LEANDIR DRVDIR Z3 OUT.jsonl
LEANDIR holds force-<combo>.jsonl from the forced Lean runs."""
import json, re, subprocess, sys, glob, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "isla"))
from bveval import sexp
import isla_batch as IB
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare import diffs
idsf, casesf, leandir, drv, z3, outf = sys.argv[1:7]
CH = [("local", "sharedisa_isla_splice.sail 30:", 1680), ("global", "sharedisa_isla_splice.sail 35:", 1679),
      ("status", "sharedisa_isla_splice.sail 39:", 2887)]
COMBOS = list(itertools.product((0, 1), repeat=3))
def combo_tag(c): return ",".join(f"{s}={v}" for (_, _, s), v in zip(CH, c))
BOOLOPS = {"=", "not", "and", "or", "xor", "=>", "distinct", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"}
def sort_of(e, sorts):
    if isinstance(e, str):
        if e.startswith("#x"): return 4 * (len(e) - 2)
        if e.startswith("#b"): return len(e) - 2
        if e in ("true", "false"): return "Bool"
        return sorts.get(e)
    h = e[0]
    if h == "_" and len(e) == 3 and e[1].startswith("bv"): return int(e[2])
    if isinstance(h, list) and h[:1] == ["_"]:
        a = sort_of(e[1], sorts)
        if not isinstance(a, int): return None
        if h[1] == "extract": return int(h[2]) - int(h[3]) + 1
        if h[1] in ("zero_extend", "sign_extend"): return a + int(h[2])
        return None
    if h in BOOLOPS: return "Bool"
    if h == "ite": return sort_of(e[2], sorts) or sort_of(e[3], sorts)
    if h == "concat":
        ws = [sort_of(x, sorts) for x in e[1:]]
        return sum(ws) if all(isinstance(w, int) for w in ws) else None
    if isinstance(h, str) and h.startswith("bv"): return sort_of(e[1], sorts)
    return None
def smt_sort(s): return "Bool" if s == "Bool" else f"(_ BitVec {s})"
DECL = re.compile(r'^\s*\((declare-const|define-const) (v\d+) (.*)\)\s*(;(.*))?$')
def parse_trace(t):
    defs = {}
    for line in t.splitlines():
        m = DECL.match(line)
        if m: defs[m.group(2)] = (m.group(1), m.group(3), (m.group(5) or ""))
    return defs
def smt_lines(defs, roots):
    cone, todo = set(), list(roots)
    while todo:
        x = todo.pop()
        if x in cone or x not in defs: continue
        cone.add(x); todo += re.findall(r"v\d+", defs[x][1])
    sorts, out = {}, []
    for x in sorted(cone, key=lambda s: int(s[1:])):
        k, body, _ = defs[x]
        if k == "declare-const":
            m = re.fullmatch(r"\(_ BitVec (\d+)\)|Bool", body.strip())
            if not m: return None, x
            sorts[x] = int(m.group(1)) if m.group(1) else "Bool"; out.append(f"(declare-const {x} {body.strip()})")
        else:
            st = sort_of(sexp(body), sorts)
            if st is None: return None, x
            sorts[x] = st; out.append(f"(define-fun {x} () {smt_sort(st)} {body})")
    return (out, sorts), None
def z3run(q):
    p = subprocess.run([z3, "-in", "-T:60"], input=q, capture_output=True, text=True)
    return (p.stdout.split("\n")[0].strip() or p.stderr[:80])
def lit(v, w): return "true" if v is True else "false" if v is False else f"(_ bv{v} {w})"
cases = {c["id"]: c for c in IB.parse_cases(casesf)} if hasattr(IB, "parse_cases") else None
lean = {}
for c in COMBOS:
    f = os.path.join(leandir, "force-" + "".join(map(str, c)) + ".jsonl")
    lean[c] = {json.loads(l)["id"]: json.loads(l) for l in open(f) if l.startswith('{"id')}
batches = {}
for f in glob.glob(os.path.join(drv, "**", "cases.txt"), recursive=True):
    for i, l in enumerate(x for x in open(f) if x.strip()): batches[l.split()[0]] = (os.path.dirname(f), i)
out = open(outf, "w")
tcache = {}
for cid in [l.strip() for l in open(idsf) if l.strip()]:
    d, idx = batches[cid]
    if d not in tcache:
        raw = open(os.path.join(d, "w", "trace.log")).read()
        tcache = {d: [(t, parse_trace(t)) for t in re.split(r"(?m)^(?=\(trace\b)", raw) if t.startswith("(trace")]}
    c = cases[cid]
    segs = []
    for t, defs in tcache[d]:
        parts = re.split(r"\(write-reg \|sharedisa_case\| nil #x[0-9a-f]{8}\)", t)[1:]
        if idx >= len(parts): continue
        seg = parts[idx]
        if any(seg == s for s, _, _ in segs): continue
        segs.append((seg, defs, t))
    verdict, notes = "c29-match", []
    for combo in COMBOS:
        L = lean[combo].get(cid)
        feasible = 0
        for seg, defs, t in segs:
            asserts = [re.sub(r"\s*;.*$", "", l.strip()) for l in seg.splitlines() if l.strip().startswith("(assert")]
            chvars = {}
            for v in set(re.findall(r"v\d+", seg)) | set(re.findall(r"v\d+", " ".join(asserts))):
                if v in defs and defs[v][0] == "declare-const":
                    for k, (name, loc, site) in enumerate(CH):
                        if loc in defs[v][2]: chvars[v] = k
            roots = [v for a in asserts for v in re.findall(r"v\d+", a)] + list(chvars)
            r, bad = smt_lines(defs, roots)
            if r is None: verdict = "c29-unsupported"; notes.append(f"sort at {bad}"); break
            lines, sorts = r
            fix = [f"(assert (= {v} {lit(bool(combo[k]) if sorts[v] == 'Bool' else combo[k], sorts[v])}))" for v, k in chvars.items()]
            res = z3run("\n".join(lines + asserts + fix + ["(check-sat)"]) + "\n")
            if res == "unsat": continue
            if res != "sat": verdict = "c29-unknown"; notes.append(res); break
            feasible += 1
            P = IB.project(seg, c)
            if L is None or P["outcome"] != L["outcome"]:
                verdict = "c29-mismatch"; notes.append(f"{combo_tag(combo)} outcome isla={P['outcome']} lean={L and L['outcome']}"); break
            if P.get("symbolic") and set(P["symbolic"]) - {f"R{n}" for n in range(31)}:
                verdict = "c29-unsupported"; notes.append(f"{combo_tag(combo)} symbolic {P['symbolic']}"); break
            other = [f for f in diffs(L, P) if not (f.startswith("x") or f == "mem")]
            if other: verdict = "c29-mismatch"; notes.append(f"{combo_tag(combo)} {','.join(other)}"); break
            # registers: last write per Rn in the segment
            eqs = []
            for n in range(31):
                ws = re.findall(r"\(write-reg \|R" + str(n) + r"\| nil (#x[0-9a-f]+|v\d+)\)", seg)
                if ws: eqs.append((ws[-1], int(L["x"][n], 16), 64))
            wm = [(m.group(1), m.group(2), int(m.group(3))) for m in re.finditer(r"\(write-mem v\d+ .*? (#x[0-9a-f]+|v\d+) (#x[0-9a-f]+|v\d+) (\d+)\)\s*$", seg, re.M)]
            lw = [m for m in L.get("mem", []) if m[0] == "w"]
            if len(wm) != len(lw): verdict = "c29-mismatch"; notes.append(f"{combo_tag(combo)} mem-count isla={len(wm)} lean={len(lw)}"); break
            for (a, v, n), (_, la, ln, lv) in zip(wm, lw):
                if n != ln: verdict = "c29-mismatch"; notes.append("mem-size"); break
                eqs.append((a, la, 64)); eqs.append((v, int(lv, 16), 8 * n))
            if verdict != "c29-match": break
            vs = [e for e, _, _ in eqs if not e.startswith("#x")]
            r2, bad = smt_lines(defs, roots + vs)
            if r2 is None: verdict = "c29-unsupported"; notes.append(f"sort at {bad}"); break
            lines2, sorts2 = r2
            conj = []
            for e, lv, w in eqs:
                if e.startswith("#x"):
                    if int(e[2:], 16) != lv: conj.append("false")
                else: conj.append(f"(= {e} (_ bv{lv} {sorts2[e]}))")
            q = "\n".join(lines2 + asserts + fix + [f"(assert (not (and true {' '.join(conj)})))", "(check-sat)"]) + "\n"
            res = z3run(q)
            if res != "unsat": verdict = "c29-mismatch" if res == "sat" else "c29-unknown"; notes.append(f"{combo_tag(combo)} values {res}"); break
        if verdict != "c29-match": break
        if feasible == 0: verdict = "c29-mismatch"; notes.append(f"{combo_tag(combo)} no feasible isla path"); break
    out.write(json.dumps({"id": cid, "c29": verdict, "paths": len(segs), "notes": notes}) + "\n")
