#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the general-register pair forms (LDP, LDPSW, STP; offset, pre- and post-index; LDNP, STNP).

Usage: gen_ldst_pair.py OUTDIR [--check]
Each form binds its segment arm (5; 4 for LDNP/STNP), proves the decode as `pairOverlapLD` / `wbOverlapST` /
`ldpOverlap` over the kit's pair execute (`pairLoad_run` / `pairStore_run` / `pairLoadNA_run` / `pairStoreNA_run`)
and ships its `FormWitness`.
"""
import sys
import os

from module_header import module_source as lean_module_source

MODES = {  # mode: (suffix, post, wback, fixed bits 25..23)
    "post": ("post_idx", True, True, 0b001),
    "pre": ("pre_idx", True and False, True, 0b011),
    "offset": ("offset", False, False, 0b010),
    "na": ("no_alloc", False, False, 0b000),
}

# kind: (decode prefix, ns prefix, L, opc0, sf free, signed, load)
KINDS = {
    "ldp": ("ldp_gen", "Ldp", 1, 0, True, False, True),
    "ldpsw": ("ldpsw", "Ldpsw", 1, 1, False, True, True),
    "stp": ("stp_gen", "Stp", 0, 0, True, False, False),
    "ldnp": ("ldnp_gen", "Ldnp", 1, 0, True, False, True),
    "stnp": ("stnp_gen", "Stnp", 0, 0, True, False, False),
}

# (kind, mode): (see, assert messages wbld, wbst, ldp, datasize)
TABLE = {
    ("ldp", "post"): (609, ["31620.113-31620.114", "31639.107-31639.108", "31658.84-31658.85", "31672.44-31672.45"]),
    ("ldp", "pre"): (610, ["31709.113-31709.114", "31728.107-31728.108", "31747.84-31747.85", "31761.44-31761.45"]),
    ("ldp", "offset"): (611, ["31798.113-31798.114", "31817.107-31817.108", "31836.84-31836.85", "31850.44-31850.45"]),
    ("ldpsw", "post"): (612, ["31887.113-31887.114", "31906.107-31906.108", "31925.84-31925.85", "31939.44-31939.45"]),
    ("ldpsw", "pre"): (613, ["31976.113-31976.114", "31995.107-31995.108", "32014.84-32014.85", "32028.44-32028.45"]),
    ("ldpsw", "offset"): (614, ["32065.113-32065.114", "32084.107-32084.108", "32103.84-32103.85", "32117.44-32117.45"]),
    ("stp", "post"): (615, ["32154.113-32154.114", "32173.107-32173.108", "32192.84-32192.85", "32206.44-32206.45"]),
    ("stp", "pre"): (616, ["32243.113-32243.114", "32262.107-32262.108", "32281.84-32281.85", "32295.44-32295.45"]),
    ("stp", "offset"): (617, ["32332.113-32332.114", "32351.107-32351.108", "32370.84-32370.85", "32384.44-32384.45"]),
    ("ldnp", "na"): (599, [None, None, "30921.84-30921.85", "30935.44-30935.45"]),
    ("stnp", "na"): (600, [None, None, "30970.84-30970.85", "30984.44-30984.45"]),
}

FORMS = [(k, m) for k in ["ldp", "ldpsw", "stp"] for m in ["post", "pre", "offset"]] + [("ldnp", "na"), ("stnp", "na")]

MODE_TITLE = {"post": "post-index", "pre": "pre-index", "offset": "signed offset", "na": "signed offset, non-temporal"}
MODE_NS = {"post": "Post", "pre": "Pre", "offset": "Offset", "na": ""}


def msg(m):
    return f'"sail-inputs/15-instrs64.sail:{m}"'


def field_lemma(name, lo, width, rhs):
    it = width
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = {rhs} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {it} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega
"""


def gen(kind, mode):
    dpre, nspre, L, opc0, sffree, signed, load = KINDS[kind]
    suffix, post, wback, am = MODES[mode]
    post = mode == "post"
    see, msgs = TABLE[(kind, mode)]
    kitmod = "PairNA" if mode == "na" else "PairDecode"
    seg, arm, narms = (4, see - 576, 26) if mode == "na" else (5, see - 602, 46)
    form = f"{dpre}_aarch64_instrs_memory_pair_general_{suffix}"
    dec = f"decode_{form}"
    ns = f"{nspre}{MODE_NS[mode]}"
    # bits 30..22: opc0, 101, V=0, am(3), L
    fixed9 = (opc0 << 8) | (0b101 << 5) | (0 << 4) | (am << 1) | L
    if sffree:
        mask = 0x7FC00000
        value = fixed9 << 22
        enc = f"x.sf +++ 0b{fixed9:09b}#9 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt"
        sffield = "  sf : BitVec 1\n"
        opcarg = "(x.sf +++ 0b0#1)"
        fields = ["sf", "imm7", "Rt2", "Rn", "Rt"]
    else:
        fixed10 = (0 << 9) | fixed9  # opc<1> = 0 for LDPSW
        mask = 0xFFC00000
        value = fixed10 << 22
        enc = f"0b{fixed10:010b}#10 +++ x.imm7 +++ x.Rt2 +++ x.Rn +++ x.Rt"
        sffield = ""
        opcarg = f"0b0{opc0}#2"
        fields = ["imm7", "Rt2", "Rn", "Rt"]
    lay = {"sf": (31, 1), "imm7": (15, 7), "Rt2": (10, 5), "Rn": (5, 5), "Rt": (0, 5)}
    flemmas = "\n".join(field_lemma(f, lay[f][0], lay[f][1], f"x.{f}") for f in fields)
    if sffree:
        flemmas += "\n" + field_lemma("opc", 30, 2, "x.sf +++ 0b0#1")
    else:
        flemmas += "\n" + field_lemma("opc", 30, 2, f"0b0{opc0}#2")
    flemmas += "\n" + field_lemma("L", 22, 1, f"0b{L}#1")
    inj = "\n".join(f"  have h_{f} := field_{f} x; rw [h, field_{f}] at h_{f}" for f in fields)
    onto = ", ".join(f"word.extractLsb' {lay[f][0]} {lay[f][1]}" for f in fields)
    slices = "(Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)\n    (Sail.BitVec.slice (encode x) 15 7) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)"
    fsimp = ", ".join(f"field_{f}" for f in fields + ["opc", "L"])
    if sffree:
        dsz = "if x.sf = 1#1 then 64 else 32"
        offset = "if x.sf = 1#1 then sign_extend x.imm7 64 <<< (3 : Int) else sign_extend x.imm7 64 <<< (2 : Int)"
        hdproof = "unfold dsz; split <;> simp"
        sfcases = "rcases x with ⟨sf, imm7, Rt2, Rn, Rt⟩\n  rcases bit1_cases sf with rfl | rfl <;>"
    else:
        dsz = "32"
        offset = "sign_extend x.imm7 64 <<< (2 : Int)"
        hdproof = "simp [dsz]"
        sfcases = "rcases x with ⟨imm7, Rt2, Rn, Rt⟩\n  ·"
    tc = "true" if wback else "(x.Rn.toNat != 31)"
    wbov = "((x.Rt.toNat == x.Rn.toNat) || (x.Rt2.toNat == x.Rn.toNat)) && (x.Rn.toNat != 31)" if wback else "false"
    stsimp = (f"simp (config := {{decide := true}}) [{dec}, wbDecodeST, execBody, dsz, offset, tc, SIMPOV\n"
              "      undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked, Int.toNatChecked,\n"
              "      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert, PreSail.assert] <;> rfl")
    if wback:
        P = "(Rt.toNat = Rn.toNat ∨ Rt2.toNat = Rn.toNat) ∧ ¬Rn.toNat = 31"
        pat = "⟨sf, imm7, Rt2, Rn, Rt⟩" if sffree else "⟨imm7, Rt2, Rn, Rt⟩"
        cases = "rcases bit1_cases sf with rfl | rfl <;>\n      " if sffree else ""
        sp = stsimp.replace("SIMPOV", "ho, hq,").replace("\n", "\n  ")
        stproof = (f"  rcases x with {pat}\n"
                   f"  have ho : ovST {pat} = decide ({P}) := by\n"
                   f"    unfold ovST; rw [Bool.eq_iff_iff]; simp\n"
                   f"  by_cases hP : {P}\n"
                   f"  · rw [decide_eq_true hP] at ho\n"
                   f"    have hq := eq_true hP\n"
                   f"    {cases}{sp}\n"
                   f"  · rw [decide_eq_false hP] at ho\n"
                   f"    have hq := eq_false hP\n"
                   f"    {cases}{sp}")
    else:
        stproof = "  " + sfcases + "\n    " + stsimp.replace("SIMPOV", "ovST,")
    title = f"{nspre.upper()} ({MODE_TITLE[mode]})"
    what = "a general-register pair load" if load else "a general-register pair store"
    if mode == "na":
        nap = "⟨sf, imm7, Rt2, Rn, Rt⟩"
        ov = "(ovLDP x)" if load else "false"
        memop = ".MemOp_LOAD" if load else ".MemOp_STORE"
        prog = "pairLoadNAProg" if load else "pairStoreNAProg"
        ovdef = ("/-- The two transfer registers coincide. -/\ndef ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat\n\n"
                 if load else "")
        body = f"""{ovdef}noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_no_alloc (dsz x) {memop} x.Rn.toNat true (offset x) false rtU
    x.Rt.toNat x.Rt2.toNat (tc x) false

private theorem decodeBody (x : Fields) (s : State) :
    {dec} x.Rt x.Rn x.Rt2 x.imm7 0b{L}#1 {opcarg} s =
      pairDecodeNA {ov} {msg(msgs[2])} {msg(msgs[3])} true (execBody x) s := by
  rcases x with {nap}
  rcases bit1_cases sf with rfl | rfl <;>
    simp (config := {{decide := true}}) [{dec}, pairDecodeNA, ldpBlock, execBody, dsz, offset, tc,{" ovLDP," if load else ""}
      undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked, Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  ldpOverlap b {ov} fun rtU => {prog} (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = ({prog} (dsz x) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x)).run u := by
  unfold execBody
  exact {prog.replace("Prog", "")}_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) rtU (tc x) u hm

theorem decode_eq : EodCases.DecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact pairDecodeNA_run b _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs hu hm))

noncomputable def spec : FormSpec form :=
  EodCases.spec D [] ldstReads (fun b x => ldpOverlap_reads b _ fun _ => {prog}_reads _ _ _ _ _ _ _)
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  PairEffects.effects D [] ldstReads _ encode (fun b x => ldpOverlap_fx b _ fun _ => {prog}_fx _ _ _ _ _ _ _)
"""
    elif load:
        sg = "true" if signed else "false"
        hd = (f"(dsz x = 32 ∧ {sg} = false) ∨ (dsz x = 64 ∧ {sg} = false) ∨ (dsz x = 32 ∧ {sg} = true)")
        body = f"""/-- The writeback overlaps a transfer register. -/
def ovWB (x : Fields) : Bool := {wbov}

/-- The two transfer registers coincide. -/
def ovLDP (x : Fields) : Bool := x.Rt.toNat == x.Rt2.toNat

noncomputable def execBody (x : Fields) (rtU wbU wb : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_LOAD x.Rn.toNat false (offset x) {str(post).lower()} rtU {sg}
    x.Rt.toNat x.Rt2.toNat (tc x) wbU wb

private theorem decodeBody (x : Fields) (s : State) :
    {dec} x.Rt x.Rn x.Rt2 x.imm7 0b{L}#1 {opcarg} s =
      pairDecodeLD (ovWB x) (ovLDP x) {str(wback).lower()} {msg(msgs[0])} {msg(msgs[2])}
        {msg(msgs[3])} true (execBody x) s := by
  {sfcases}
    simp (config := {{decide := true}}) [{dec}, pairDecodeLD, wbldBlock, ldpBlock, execBody, dsz, offset, tc, ovWB,
      ovLDP, undefined_MemOp, Sail.BitVec.access, Sail.BitVec.join1, Sail.Int.toNatChecked, Int.toNatChecked,
      natCast_bne31, natCast_beq, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  pairOverlapLD b (ovWB x) (ovLDP x) {str(wback).lower()} fun rtU wbU wb =>
    pairLoadProg (dsz x) {sg} x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} wb wbU rtU (tc x)

private theorem exec (x : Fields) (rtU wbU wb : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU wbU wb u = (pairLoadProg (dsz x) {sg} x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} wb wbU rtU (tc x)).run u := by
  unfold execBody
  exact pairLoad_run (dsz x) {sg} (by {hdproof}) x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} wb wbU rtU (tc x) u hm

theorem decode_eq : EodCases.DecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact pairDecodeLD_run b _ _ _ _ _ _ true rfl _ _ _ hb hm.nRW hm.aa64el0
    (fun rtU wbU wb u hu => exec x rtU wbU wb u (memReady_regs hu hm))

noncomputable def spec : FormSpec form :=
  EodCases.spec D [] ldstReads (fun b x => pairOverlapLD_reads b _ _ _ fun _ _ _ => pairLoadProg_reads _ _ _ _ _ _ _ _ _ _ _)
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  PairEffects.effects D [] ldstReads _ encode (fun b x => pairOverlapLD_fx b _ _ _ fun _ _ _ => pairLoadProg_fx _ _ _ _ _ _ _ _ _ _ _)
"""
    else:
        body = f"""/-- The writeback overlaps a transfer register. -/
def ovST (x : Fields) : Bool := {wbov}

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_pair_general_post_idx (dsz x) .MemOp_STORE x.Rn.toNat false (offset x) {str(post).lower()} rtU false
    x.Rt.toNat x.Rt2.toNat (tc x) false {str(wback).lower()}

private theorem decodeBody (x : Fields) (s : State) :
    {dec} x.Rt x.Rn x.Rt2 x.imm7 0b{L}#1 {opcarg} s =
      wbDecodeST (ovST x) {msg(msgs[1])} (execBody x) s := by
{stproof}

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  wbOverlapST b (ovST x) fun rtU =>
    pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} {str(wback).lower()} false rtU (tc x)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) :
    execBody x rtU u = (pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} {str(wback).lower()} false rtU (tc x)).run u := by
  unfold execBody
  exact pairStore_run (dsz x) (by unfold dsz; split <;> simp) x.Rn x.Rt x.Rt2 (offset x) {str(post).lower()} {str(wback).lower()} false rtU (tc x) u hm

theorem decode_eq : EodCases.DecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs hu hm))

noncomputable def spec : FormSpec form :=
  EodCases.spec D [] ldstReads (fun b x => wbOverlapST_reads b _ fun _ => pairStoreProg_reads _ _ _ _ _ _ _ _ _ _)
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  PairEffects.effects D [] ldstReads _ encode (fun b x => pairOverlapST_fx b _ fun _ => pairStoreProg_fx _ _ _ _ _ _ _ _ _ _)
"""
    text = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.{kitmod}
import IsaWitness.Std.Inventory

/-! {title}: {what}. Generated by `tools/gen_ldst_pair.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.{ns}

abbrev form : Form := .«{form}»

structure Fields where
{sffield}  imm7 : BitVec 7
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  {enc}

{flemmas}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x{mask:08X}#32 = 0x{value:08X}#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
{inj}
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) : ∃ x, encode x = word := by
  refine ⟨⟨{onto}⟩, ?_⟩
  replace h : word &&& 0x{mask:08X}#32 = 0x{value:08X}#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

private theorem binding (x : Fields) : Binding (encode x) {see}
    ({dec} x.Rt x.Rn x.Rt2 x.imm7 0b{L}#1 {opcarg}) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x{mask:08X}#32 = 0x{value:08X}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by
    change {seg} < 9
    decide
  let arm := List.get segments[{seg}] ⟨{arm}, by change {arm} < {narms}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := by
    rfl
  have certificate : certifiedSegment catalog {seg} 0x{mask:08X}#32 0x{value:08X}#32 none {see} = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change {dec}
    {slices}
    {{ s with regs := Register.SEE.set {see} s.regs }} = _
  simp only [Sail.BitVec.slice, {fsimp}]

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := {dsz}

/-- The scaled immediate offset. -/
def offset (x : Fields) : BitVec 64 := {offset}

/-- The access is tag-checked. -/
def tc (x : Fields) : Bool := {tc}

{body}
noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step

end IsaWitness.Std.Forms.LoadStore.{ns}
"""
    return ns, text


def main():
    out = sys.argv[1]
    check = "--check" in sys.argv
    bad = 0
    only = [a for a in sys.argv[2:] if not a.startswith("--")]
    for kind, mode in FORMS:
        ns, text = gen(kind, mode)
        if only and ns not in only:
            continue
        path = os.path.join(out, f"{ns}.lean")
        text = lean_module_source(text)
        if check:
            if not os.path.exists(path) or open(path).read() != text:
                print(f"stale: {path}")
                bad = 1
        else:
            os.makedirs(out, exist_ok=True)
            open(path, "w").write(text)
    sys.exit(bad)


if __name__ == "__main__":
    main()
