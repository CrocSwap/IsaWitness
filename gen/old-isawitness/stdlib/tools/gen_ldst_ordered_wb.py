#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for LDAPR_WB and STLR_WB."""
import os, re
from pathlib import Path

from module_header import module_renderer

lean_module_source = module_renderer(
    "prog_reads",
)

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()

SEGS = {}
for i in [3, 4]:
    txt = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S0{i}.lean").read()
    rb = txt[txt.find("def routes"):txt.find("noncomputable def actions")]
    SEGS[i] = [int(m) for m in re.findall(r",\s*(\d+)⟩", rb)]

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Ordered"
os.makedirs(OUT_DIR, exist_ok=True)

def field_lemma(name, lo, width):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = x.{name} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

# (Mod, form_name, seg, kind)
FORMS = [
    ("LDAPR_WB", "ldapr_aarch64_instrs_memory_ordered_rcpc_writeback", 3, "ldapr"),
    ("STLR_WB",  "stlr_aarch64_instrs_memory_ordered_writeback",       4, "stlr"),
]

for mod, form_name, seg, kind in FORMS:
    vals = re.findall(rf"«{form_name}» => (0x[0-9A-Fa-f]+)#32", INV)
    mask_hex, val_hex = vals[0], vals[1]
    val_int = int(val_hex, 16)
    see = int(re.search(rf"«{form_name}» => (\d+)\b", INV).group(1))
    arm_idx = SEGS[seg].index(see)
    seg_len = len(SEGS[seg])
    decode_fn = f"decode_{form_name}"

    # mask: 0xBFFFFC00 -> bit 31 = 1, bit 30 = sz, bits 29..10 = mid20, bits 9..5 = Rn, bits 4..0 = Rt
    mid20 = (val_int >> 10) & 0xFFFFF
    fields = [("sz", 30, 1), ("Rn", 5, 5), ("Rt", 0, 5)]
    encode_def = f"def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ {mid20}#20 +++ x.Rn +++ x.Rt"
    fields_decl = "structure Fields where\n" + "\n".join(f"  {n} : BitVec {w}" for n, _, w in fields)
    field_lemmas = "\n\n".join(field_lemma(n, lo, w) for n, lo, w in fields)
    inj_lines = "\n".join(f"  have h_{n} := congrArg (fun w : BitVec 32 => w.extractLsb' {lo} {w}) h\n  rw [field_{n}, field_{n}] at h_{n}" for n, lo, w in fields)
    onto_wit = "⟨" + ", ".join(f"word.extractLsb' {lo} {w}" for _, lo, w in fields) + "⟩"

    if kind == "ldapr":
        prog_def = """def dsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32
def off (x : Fields) : Nat := if x.sz = 1#1 then 8 else 4

def prog (bti : Bool) (x : Fields) : Prog :=
  wbOverlapLD bti ((x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)) fun wb wbU =>
    rcpcLoadWBProg (dsz x) (dsz x) (off x) x.Rn x.Rt wb wbU

private theorem prog_reads (bti : Bool) (x : Fields) : (prog bti x).Reads AtomicReads.ldstReads :=
  wbOverlapLD_reads_ar bti _ fun wb wbU => rcpcLoadWBProg_reads (dsz x) (dsz x) (off x) x.Rn x.Rt wb wbU"""
        exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hnt : ((x.Rn.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rn.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsz2 : (1#1 : BitVec 1) +++ 0#1 = 2#2 := rfl
    have hdsz : Int.shiftl 8 (2#2 : BitVec 2).toNat = 32 := rfl
    have hoff : Int.shiftl 1 (2#2 : BitVec 2).toNat = 4 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    have h4nat : Sail.Int.toNatChecked (4 : Int) = 4 := rfl
    have hnn : Sail.Int.toNatChecked (x.Rn.toNat : Int) = x.Rn.toNat := by simp [Sail.Int.toNatChecked]
    have htn : Sail.Int.toNatChecked (x.Rt.toNat : Int) = x.Rt.toNat := by simp [Sail.Int.toNatChecked]
    simp only [{decode_fn}, prog, dsz, off, h0, hsz2, hdsz, hoff, h32nat, h4nat, hnn, htn, h31, hnt,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeLD2_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun wb wbU u hu =>
      rcpcLoadWB_run 32 32 4 (by decide) (by decide) (by decide) x.Rn x.Rt wb wbU u (memReady_of_regs_eq hu hmr)
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsz3 : (1#1 : BitVec 1) +++ 1#1 = 3#2 := rfl
    have hdsz : Int.shiftl 8 (3#2 : BitVec 2).toNat = 64 := rfl
    have hoff : Int.shiftl 1 (3#2 : BitVec 2).toNat = 8 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    have h8nat : Sail.Int.toNatChecked (8 : Int) = 8 := rfl
    have hnn : Sail.Int.toNatChecked (x.Rn.toNat : Int) = x.Rn.toNat := by simp [Sail.Int.toNatChecked]
    have htn : Sail.Int.toNatChecked (x.Rt.toNat : Int) = x.Rt.toNat := by simp [Sail.Int.toNatChecked]
    simp only [{decode_fn}, prog, dsz, off, h1, hsz3, hdsz, hoff, h64nat, h8nat, hnn, htn, h31, hnt,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeLD2_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun wb wbU u hu =>
      rcpcLoadWB_run 64 64 8 (by decide) (by decide) (by decide) x.Rn x.Rt wb wbU u (memReady_of_regs_eq hu hmr)"""
    else:
        prog_def = """def dsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32
def off (x : Fields) : Int := if x.sz = 1#1 then -8 else -4

def prog (bti : Bool) (x : Fields) : Prog :=
  wbOverlapST bti ((x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)) fun rtU =>
    orderedStoreWBProg (dsz x) (off x) x.Rn x.Rt rtU

private theorem prog_reads (bti : Bool) (x : Fields) : (prog bti x).Reads AtomicReads.ldstReads :=
  wbOverlapST_reads_ar bti _ fun rtU => orderedStoreWBProg_reads (dsz x) (off x) x.Rn x.Rt rtU"""
        exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hnt : ((x.Rn.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rn.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsz2 : (1#1 : BitVec 1) +++ 0#1 = 2#2 := rfl
    have hdsz : Int.shiftl 8 (2#2 : BitVec 2).toNat = 32 := rfl
    have hoff : (Neg.neg 1 : Int) *i (Int.shiftl 1 (2#2 : BitVec 2).toNat) = -4 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    simp only [{decode_fn}, prog, dsz, off, h0, hsz2, hdsz, hoff, h32nat, h31, hnt,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeST_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun rtU u hu =>
      orderedStoreWB_run 32 32 (-4) (by decide) x.Rn x.Rt rtU u (memReady_of_regs_eq hu hmr)
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsz3 : (1#1 : BitVec 1) +++ 1#1 = 3#2 := rfl
    have hdsz : Int.shiftl 8 (3#2 : BitVec 2).toNat = 64 := rfl
    have hoff : (Neg.neg 1 : Int) *i (Int.shiftl 1 (3#2 : BitVec 2).toNat) = -8 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    simp only [{decode_fn}, prog, dsz, off, h1, hsz3, hdsz, hoff, h64nat, h31, hnt,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeST_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun rtU u hu =>
      orderedStoreWB_run 64 64 (-8) (by decide) x.Rn x.Rt rtU u (memReady_of_regs_eq hu hmr)"""

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.OrderedWB

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_ordered_wb.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.OrderedWB
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LoadStore.Ordered.{mod}

abbrev form : Form := .«{form_name}»

{fields_decl}

{encode_def}

{field_lemmas}

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& {mask_hex}#32 = {val_hex}#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
{inj_lines}
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value)
    (_ : ∀ c ∈ form.reserved, word &&& c.1 ≠ c.2) : ∃ x, encode x = word := by
  refine ⟨{onto_wit}, ?_⟩
  replace h : word &&& {mask_hex}#32 = {val_hex}#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

{prog_def}

private theorem decode_eq : EodCases.DecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog {seg} {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (BtiStep.ready_see form s ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sz := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega
  change {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp (config := {{decide := true}}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_size]
  let st := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decode_fn} _ _ _ st = (prog b x).run st
{exec_step}

noncomputable def spec : FormSpec form :=
  EodCases.spec prog [] AtomicReads.ldstReads prog_reads encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  EodCases.spec_step decode_eq

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Ordered.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
print("Generated LDAPR_WB and STLR_WB")
