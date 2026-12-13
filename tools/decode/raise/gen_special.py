#!/usr/bin/env python3
"""Generate Special.lean: clause lemmas for inventory forms whose reserved cube fixes one decode
argument to the literal that the decode function rejects first with `Error_See`.
Usage: gen_special.py SRC_ROOT OUT_ROOT. Other special clauses come from SpecialHand.lean."""
import re, sys, os
SRC, OUT = sys.argv[1], sys.argv[2]
sys.argv = ["x", SRC, OUT]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_arms.py")).read().split("specials, tsv = ")[0])
fns = {}
for p in sorted(os.listdir(f"{SRC}/model/ArmFull/Fn")):
    t = open(f"{SRC}/model/ArmFull/Fn/{p}").read()
    for m in re.finditer(r"noncomputable def (\w+) (.*?) : SailM Unit := do\n(.*?)(?=\n\n\n|\Z)", t, re.S):
        fns[m.group(1)] = (re.findall(r"\((\w+) :", m.group(2)), m.group(3))

def cubes_of(t):
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9A-Fa-f]+)#32,\s*(0x[0-9A-Fa-f]+)#32\)", t or "")]
FORMS = sorted((f for f in forms.values() if f["idx"] is not None), key=lambda f: f["idx"])
def refutes(A, X, res):
    ks = []
    for m, v in cubes_of(res):
        k = m & A & (X ^ v)
        if not k: return None
        ks.append(k)
    return ks
def derivable(A, X, mask, value, res):
    return not (mask & ~A & 0xFFFFFFFF) and X & mask == value and refutes(A, X, res) is not None
def reslist(res):
    return "[" + ", ".join(f"(0x{m:08X}#32, 0x{v:08X}#32)" for m, v in cubes_of(res)) + "]"
def miss_block(hname, lhs, res, A, X, ind):
    """`have hname : lhs.all ... = true` from hA refuting each reserved cube."""
    cs = cubes_of(res)
    o = [f"{ind}have {hname} : ({lhs}).all (fun c => w &&& c.1 != c.2) = true := by"]
    if not cs:
        o.append(f"{ind}  rfl"); return o
    o.append(wrap_text(f"{ind}  rw [show {lhs} = {reslist(res)} from rfl]", len(ind) + 6))
    o.append(f"{ind}  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]")
    ts = [f"miss_cube hA 0x{k:08X}#32 (by decide) (by decide) (by decide)" for k in refutes(A, X, res)]
    o.append(wrap_text(f"{ind}  exact " + (ts[0] if len(ts) == 1 else "⟨" + ", ".join(ts) + "⟩"), len(ind) + 4))
    return o
def neg_block(hname, lhs, res, ind):
    cs = cubes_of(res)
    o = [f"{ind}have {hname} : ({lhs}).all (fun c => w &&& c.1 != c.2) = true := by"]
    o.append(wrap_text(f"{ind}  rw [show {lhs} = {reslist(res)} from rfl]", len(ind) + 6))
    o.append(f"{ind}  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]")
    ns = [f"cube{i}" for i in range(len(cs))]
    o.append(f"{ind}  exact " + (ns[0] if len(ns) == 1 else "⟨" + ", ".join(ns) + "⟩"))
    return o
def root_off(r, hm, hres, ind):
    nm = f"nonInventoryRoots{r['chunk']}[{r['pos']}]"
    gl = r["guard"]
    return [f"{ind}have off := disabled_of_scope_res c.scope {nm}",
            wrap_text(f"{ind}  ({mempath(r['chunk'], r['pos'])}) {hm} {hres}", len(ind) + 4),
            wrap_text(f"{ind}simp only [NonInvRoot.enabled, show {nm}.guard = {gl} from rfl, {gl}, List.any_cons, "
                      f"List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at off", len(ind) + 2)]
def raise_own(see, r, args, ind):
    rr = "(real := real) " if r["name"] in REAL else ""
    return [wrap_text(f"{ind}exact raise_{see} {rr}_ (c.ready.see {see}) "
                      f"{' '.join(offs(len(r['feats'])))} {args}", len(ind) + 2)]
def cover_proof(see, g, act, M, V):
    """Clauses whose own row has reserved cubes, each covered by a form or root derivable from fixed bits."""
    call = re.match(r"(decode_\w+)((?: .*)?)$", act)
    own_form = forms.get(see) if see not in noninv else None
    own_root = noninv.get(see)
    row = own_root or own_form
    if not call or not row or (M, V) != (row["mask"], row["value"]): return None
    cs = cubes_of(row["reserved"])
    if not cs: return None
    if own_root and (see not in raise_mod or own_root["feats"] is None): return None
    body = []
    for i, (cm, cv) in enumerate(cs):
        A, X = cm | M, cv | V
        b = [f"  by_cases cube{i} : w &&& 0x{cm:08X}#32 = 0x{cv:08X}#32", "  · have hA := pat_join cube" + str(i) + " pat"]
        fc = [f for f in FORMS if derivable(A, X, f["mask"], f["value"], f["reserved"])]
        rc = [(s2, r) for s2, r in noninv.items() if s2 != see and own_root and r["feats"] == own_root["feats"]
              and derivable(A, X, r["mask"], r["value"], r["reserved"])]
        if fc:
            f = fc[0]; lhs = f"Form.reserved .«{f['ctor']}»"
            b += miss_block("r1", lhs, f["reserved"], A, X, "    ")
            b += [f"    exact (form_contra_res c.none IsaWitness.Std.Form.«{f['ctor']}»",
                  f"      (List.mem_of_getElem? (i := {f['idx']}) (by rfl)) (sub_pat hA (by decide) (by decide)) r1).elim"]
        elif rc:
            s2, r = rc[0]; lhs = f"nonInventoryRoots{r['chunk']}[{r['pos']}].reserved"
            b += miss_block("r1", lhs, r["reserved"], A, X, "    ")
            b += root_off(r, "(sub_pat hA (by decide) (by decide))", "r1", "    ")
            b += raise_own(see, own_root, call[2].strip(), "    ")
        else:
            return None
        body += b
    if own_form:
        f = own_form
        body += neg_block("r0", f"Form.reserved .«{f['ctor']}»", f["reserved"], "  ")
        body += [f"  exact (form_contra_res c.none IsaWitness.Std.Form.«{f['ctor']}»",
                 f"    (List.mem_of_getElem? (i := {f['idx']}) (by rfl)) pat r0).elim"]
    else:
        r = own_root
        body += neg_block("r0", f"nonInventoryRoots{r['chunk']}[{r['pos']}].reserved", r["reserved"], "  ")
        body += root_off(r, "pat", "r0", "  ")
        body += raise_own(see, r, call[2].strip(), "  ")
    return body

out, done, hand, imports = [], [], [], set()
for l in open(f"{OUT}/special.tsv").read().splitlines()[1:]:
    fam, seg, see, g, act = l.split("\t"); see = int(see)
    f = forms.get(see)
    call = re.match(r"(decode_\w+)((?: .*)?)$", act)
    cubes = re.findall(r"\((0x[0-9A-Fa-f]+)#32,\s*(0x[0-9A-Fa-f]+)#32\)", f["reserved"]) if f else []
    ok = None
    if f and call and len(cubes) == 1 and f["name"] in fns:
        names, body = fns[f["name"]]
        args = re.findall(r"\(fld w (\d+) (\d+)\)", call[2])
        cm, cv = int(cubes[0][0], 16), int(cubes[0][1], 16)
        extra = cm & ~f["mask"] & 0xFFFFFFFF
        for (lo, ln), nm in zip(args, names):
            lo, ln = int(lo), int(ln)
            if (((1 << ln) - 1) << lo) == extra:
                lit = (cv >> lo) & ((1 << ln) - 1)
                m = re.match(r"(?:\s*let [^\n]*\n)*\s*if \(\((\w+) == 0b([01]+)#(\d+)\) : Bool\)\s*then sailThrow \(\(Error_See \"(\w+)\"\)\)", body)
                if m and m[1] == nm and int(m[2], 2) == lit and int(m[3]) == ln:
                    ok = (lo, ln, lit, m[4])
    if not ok:
        M, V = pos(parse_guard(g))
        body = cover_proof(see, g, act, M, V)
        if body is None:
            hand.append(see); continue
        if see in noninv: imports.add(raise_mod[see])
        out.append(wrap_text(f"public theorem special_{see} {{real : Type}} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c : Ctx w s) :", 4))
        out.append(wrap_text(f"    ArmEnds w s ⟨⟨{g}, {see}⟩, {act}⟩ := by", 6))
        out.append("  intro test")
        out.append(wrap_text(f"  have pat := pat_of ({g}) 0x{M:08X}#32 0x{V:08X}#32 (by decide +kernel) (by decide +kernel) test", 4))
        out += body + [""]
        done.append(see); continue
    lo, ln, lit, tag = ok
    M, V = pos(parse_guard(g))
    out.append(wrap_text(f"public theorem special_{see} {{real : Type}} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c : Ctx w s) :", 4))
    out.append(wrap_text(f"    ArmEnds w s ⟨⟨{g}, {see}⟩, {act}⟩ := by", 6))
    out.append("  intro test")
    out.append(wrap_text(f"  have pat := pat_of ({g}) 0x{M:08X}#32 0x{V:08X}#32 (by decide +kernel) (by decide +kernel) test", 4))
    out.append(f"  by_cases cube : w &&& 0x{cm:08X}#32 = 0x{cv:08X}#32")
    out.append(f"  · have h0 : fld w {lo} {ln} = {lit}#{ln} :=")
    out.append(f"      (sliceOfMask (lo := {lo}) (len := {ln}) cube (by decide)).trans (by decide)")
    out.append(f"    refine Or.inl ⟨.Error_See \"{tag}\", ?_⟩")
    out.append("    apply Exists.intro")
    out.append("    refine ⟨?_, rfl⟩")
    out.append(f"    unfold {call[1]}")
    out.append("    simp only [h0, bind, EStateM.bind, beq_self_eq_true, ↓reduceIte]")
    out.append("    rfl")
    out.append(f"  · exact (form_contra_res c.none")
    out.append(f"      IsaWitness.Std.Form.«{f['ctor']}»")
    out.append(f"      (List.mem_of_getElem? (i := {f['idx']}) (by rfl)) pat")
    out.append(f"      (by rw [show Form.reserved")
    out.append(f"            .«{f['ctor']}»")
    out.append(f"            = [(0x{cm:08X}#32, 0x{cv:08X}#32)] from rfl]; simp [cube])).elim")
    out.append("")
    done.append(see)
hdr = ["module", f"public import {NS}.SpecialHand", "public import IsaWitness.ModelIface.Decode.FixedBits"]
hdr += [f"public import {NS}.{m}" for m in sorted(imports)] + ["",
       "/-! S7c: clauses whose row reserves cubes: the decode function first throws `Error_See` on the",
       "cube, or the cube lies in another form or root. Generated by tools/decode/raise/gen_special.py;",
       "the rest are in `SpecialHand`. -/",
       "open Sail ArmFull ArmFull.Functions",
       "open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Decode.SimdRouting",
       "open IsaWitness.ModelIface.Decode",
       "set_option maxRecDepth 100000", "", f"namespace {NS}", "", open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "facts_vars.lean")).read()]
d = f"{OUT}/{NS.replace('.', '/')}"
os.makedirs(d, exist_ok=True)
def rewrap(lines):
    res = []
    for blk in lines:
        for l in blk.split("\n"):
            if len(l) > 100:
                lead = len(l) - len(l.lstrip(" "))
                l = wrap_text(l, lead + 4)
            res.append(l)
    return res
open(f"{d}/Special.lean", "w").write("\n".join(hdr + rewrap(out) + [f"end {NS}", ""]))
print("generated", len(done), "hand", hand)
