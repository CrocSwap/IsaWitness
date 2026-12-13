#!/usr/bin/env python3
"""Write the hand-written special clauses (26, 990, 1179, 275) into SpecialHand.lean.
Usage: gen_hand.py SRC_ROOT OUT_ROOT (OUT_ROOT/special.tsv from gen_arms.py)."""
import os, sys, re
SRC_, OUT_ = sys.argv[1], sys.argv[2]
HERE_ = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE_, 'gen_arms.py')).read().split('specials, tsv = ')[0])
sp = {l.split("\t")[2]: l.split("\t") for l in open(f"{OUT_}/special.tsv").read().splitlines()[1:]}


def hdr(see):
    fam, seg, _, g, act = sp[str(see)]
    return (wrap_text(f"public theorem special_{see} {{real : Type}} [SailReal real] (pc : Int) (w : BitVec 32) "
                      f"(s : State) (c : Ctx w s) :", 4)
            + "\n" + wrap_text(f"    ArmEnds w s ⟨⟨{g}, {see}⟩, {act}⟩ := by", 6)), g, act


def patline(g, M, V):
    return wrap_text(f"  have pat := pat_of ({g}) 0x{M:08X}#32 0x{V:08X}#32 (by decide +kernel) "
                     f"(by decide +kernel) test", 4)


def offlines(r):
    nm = f"nonInventoryRoots{r['chunk']}[{r['pos']}]"
    return [f"  have off := disabled_of_scope c.scope {nm}",
            wrap_text(f"    ({mempath(r['chunk'], r['pos'])}) pat rfl", 6),
            wrap_text(f"  simp only [NonInvRoot.enabled, show {nm}.guard = {r['guard']} from rfl, {r['guard']}, "
                      f"List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at off", 4)]


out = []
for see in (26, 990):
    h, g, act = hdr(see)
    r = noninv[see]
    M, V = pos(parse_guard(g))
    call = re.search(r"\(do \((decode_\w+)((?: \(fld w \d+ \d+\))+)\)\)$", act)
    out += [h, "  intro test", patline(g, M, V),
            "  have h14 : BitVec.access w 14 = 0#1 := by",
            "    have := congrArg (fun x => BitVec.access x 14) pat",
            "    simpa [BitVec.access] using this",
            "  have h15 : BitVec.access w 15 = 0#1 := by",
            "    have := congrArg (fun x => BitVec.access x 15) pat",
            "    simpa [BitVec.access] using this"] + offlines(r) + [
            "  have hcond : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 14]) != 0#1 ||",
            "      BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 15]) != 0#1) = false := by",
            "    rw [h14, h15]",
            "    decide",
            wrap_text(f"  refine Ends.congr (fun x t he => ?_) (raise_{see} _ (c.ready.see {see}) off{call[2]})", 4),
            "  rw [← he]",
            "  split",
            "  · rename_i h",
            "    rw [hcond] at h",
            "    exact absurd h (by decide)",
            "  · rfl", ""]

r = noninv[1179]
h, g, act = hdr(1179)
M, V = pos(parse_guard(g))
out += ["/-- `decode_FMMLA_Z_ZZZ_S` raises `Error_Undefined` when SVE and F32MM are off. -/",
        "public theorem raise_1179 {real : Type} [SailReal real] (s : State) (hr : DecodeReady s)",
        "    (off0 : featureAt s.regs .FEAT_SVE = false) (off1 : featureAt s.regs .FEAT_F32MM = false)",
        "    (Zm Zn Zda : BitVec 5) :",
        "    Ends (decode_FMMLA_Z_ZZZ_S (real := real) Zm Zn Zda) s := by",
        "  nonInvEnds decode_FMMLA_Z_ZZZ_S [HaveSVE, HaveSVEFP32MatMulExt, off0, off1]", "",
        h, "  intro test", patline(g, M, V)] + offlines(r) + [
        "  exact raise_1179 (real := real) _ (c.ready.see 1179) off.1 off.2",
        "    (fld w 16 5) (fld w 5 5) (fld w 0 5)", ""]

h, g, act = hdr(275)
M, V = pos(parse_guard(g))
f = forms[275]
cm, cv = [(int(a, 16), int(b, 16)) for a, b in
          re.findall(r"\((0x[0-9A-Fa-f]+)#32,\s*(0x[0-9A-Fa-f]+)#32\)", f["reserved"])][0]
ct = f["ctor"]
out += [h, "  intro test", patline(g, M, V),
        f"  by_cases cube0 : w &&& 0x{cm:08X}#32 = 0x{cv:08X}#32",
        "  · have hopc : fld w 15 2 = 2#2 :=",
        "      (sliceOfMask (lo := 15) (len := 2) cube0 (by decide)).trans (by decide)",
        "    have hft : fld w 22 2 = 1#2 :=",
        "      (sliceOfMask (lo := 22) (len := 2) cube0 (by decide)).trans (by decide)",
        "    have hr := c.ready.see 275",
        "    cases hq : (btiFault ({ s with regs := Register.SEE.set 275 s.regs } : State) &&",
        "        featureAt (Register.SEE.set 275 s.regs) .FEAT_BTI)",
        "    · have e0 := eod_quiet _ hr.aarch64 hr.aa64el0 hq",
        "      refine Or.inl ⟨.Error_Undefined (), ?_⟩",
        f"      unfold decode_{ct}",
        "      simp only [hopc, hft, show (1#2 == 2#2) = false from by decide, Bool.false_eq_true,",
        "        ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, e0]",
        "      exact ⟨_, rfl, rfl⟩",
        "    · obtain ⟨x0, t0, e0, b0⟩ := eod_bte _ hr.aarch64 hr.aa64el0 hq",
        "      have hb : btiFault s = true := by",
        "        simp only [Bool.and_eq_true] at hq",
        "        exact hq.1",
        "      refine Or.inr ⟨hb, _, latched_self _, x0, t0, ?_, b0⟩",
        f"      unfold decode_{ct}",
        "      simp only [hopc, hft, show (1#2 == 2#2) = false from by decide, Bool.false_eq_true,",
        "        ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, e0]",
        f"  have r0 : (Form.reserved .«{ct}»).all",
        "      (fun c => w &&& c.1 != c.2) = true := by",
        f"    rw [show Form.reserved .«{ct}» = [(0x{cm:08X}#32,",
        f"        0x{cv:08X}#32)] from rfl]",
        "    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]",
        "    exact cube0",
        f"  exact (form_contra_res c.none IsaWitness.Std.Form.«{ct}»",
        f"    (List.mem_of_getElem? (i := {f['idx']}) (by rfl)) pat r0).elim", ""]

src = '''module
public import IsaWitness.ModelIface.Decode.Raise.Ctx
public import IsaWitness.ModelIface.Decode.Raise.R22
public import IsaWitness.ModelIface.Decode.FixedBits

/-! S7c: hand proofs for the special clauses that `gen_special.py` does not generate. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Raise

''' + open(os.path.join(HERE_, "facts_vars.lean")).read() + "\n" + "\n".join(out) + "\nend IsaWitness.ModelIface.Decode.Raise\n"
open(f"{OUT_}/IsaWitness/ModelIface/Decode/Raise/SpecialHand.lean", "w").write(src)
print("raise modules", raise_mod.get(26), raise_mod.get(990))
