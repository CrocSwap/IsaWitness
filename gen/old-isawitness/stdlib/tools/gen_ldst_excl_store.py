#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for all 6 single-register Exclusive Store forms."""
import os, re
from pathlib import Path

from module_header import module_renderer

lean_module_source = module_renderer(
    "prog_reads",
)

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()

txt4 = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S04.lean").read()
rb4 = txt4[txt4.find("def routes"):txt4.find("noncomputable def actions")]
SEES4 = [int(m) for m in re.findall(r",\s*(\d+)⟩", rb4)]

FORMS = [
    ("STXR",   "stxr_aarch64_instrs_memory_exclusive_single",   False, None),
    ("STXRB",  "stxrb_aarch64_instrs_memory_exclusive_single",  False, 8),
    ("STXRH",  "stxrh_aarch64_instrs_memory_exclusive_single",  False, 16),
    ("STLXR",  "stlxr_aarch64_instrs_memory_exclusive_single",  True,  None),
    ("STLXRB", "stlxrb_aarch64_instrs_memory_exclusive_single", True,  8),
    ("STLXRH", "stlxrh_aarch64_instrs_memory_exclusive_single", True,  16),
]

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Exclusive"
os.makedirs(OUT_DIR, exist_ok=True)

def field_lemma(name, lo, width):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = x.{name} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

for mod, form_name, acqrel, fixed_dsz in FORMS:
    vals = re.findall(rf"«{form_name}» => (0x[0-9A-Fa-f]+)#32", INV)
    mask_hex, val_hex = vals[0], vals[1]
    val_int = int(val_hex, 16)
    see = int(re.search(rf"«{form_name}» => (\d+)\b", INV).group(1))
    arm_idx = SEES4.index(see)
    seg_len = len(SEES4)
    decode_fn = f"decode_{form_name}"
    ar_str = "true" if acqrel else "false"
    o0_bit = 1 if acqrel else 0
    has_sf = (fixed_dsz is None)

    # mask: 0xBFE0FC00 (sf at 30) or 0xFFE0FC00 (fixed size)
    # bits: 31..21 (11b or 1+1+9), 20..16=Rs, 15..10=6b fixed (o0 ++ 31#5), 9..5=Rn, 4..0=Rt
    low6 = (val_int >> 10) & 0x3F
    if has_sf:
        bit31 = (val_int >> 31) & 1
        mid9 = (val_int >> 21) & 0x1FF
        fields = [("sf", 30, 1), ("Rs", 16, 5), ("Rn", 5, 5), ("Rt", 0, 5)]
        encode_def = f"def encode (x : Fields) : BitVec 32 := {bit31}#1 +++ x.sf +++ {mid9}#9 +++ x.Rs +++ {low6}#6 +++ x.Rn +++ x.Rt"
        size_simp = f"""  have h_size : (encode x).extractLsb' 30 2 = {bit31}#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
        dsz_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32"
        prog_def = f"def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti {ar_str} (dsz x) x.Rn x.Rs x.Rt"
        exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [{decode_fn}, prog, dsz, h0, h31, hst, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b {ar_str} 32 32 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [{decode_fn}, prog, dsz, h1, h31, hst, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b {ar_str} 64 64 64 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr"""
    else:
        hi11 = (val_int >> 21) & 0x7FF
        size2 = (val_int >> 30) & 3
        fields = [("Rs", 16, 5), ("Rn", 5, 5), ("Rt", 0, 5)]
        encode_def = f"def encode (x : Fields) : BitVec 32 := {hi11}#11 +++ x.Rs +++ {low6}#6 +++ x.Rn +++ x.Rt"
        size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"
        dsz_fn = ""
        prog_def = f"def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti {ar_str} {fixed_dsz} x.Rn x.Rs x.Rt"
        exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [{decode_fn}, prog, h31, hst, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact exclStoreCU_run b {ar_str} {fixed_dsz} {fixed_dsz} 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr"""

    fields_decl = "structure Fields where\n" + "\n".join(f"  {n} : BitVec {w}" for n, _, w in fields)
    field_lemmas = "\n\n".join(field_lemma(n, lo, w) for n, lo, w in fields)
    inj_lines = "\n".join(f"  have h_{n} := field_{n} x; rw [h, field_{n}] at h_{n}" for n, _, _ in fields)
    onto_wit = "⟨" + ", ".join(f"word.extractLsb' {lo} {w}" for _, lo, w in fields) + "⟩"
    check_bits = [10, 11, 12, 13, 14]
    bit_lemmas = "\n".join(
        f"  have hb{b} : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) {b}]) = 1#1 := bit_join1_eq_one {b} (by decide) (sliceOfMask (lo := {b}) (len := 1) pinned (by decide))"
        for b in check_bits
    )
    hb_list = ", ".join(f"hb{b}" for b in check_bits)

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.ExclStoreCU

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_excl_store.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.ExclStoreCU
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LoadStore.Exclusive.{mod}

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

{dsz_fn}

{prog_def}

private theorem prog_reads (bti : Bool) (x : Fields) : (prog bti x).Reads ldstReads :=
  exclStoreCUProg_reads bti {ar_str} _ x.Rn x.Rs x.Rt

private theorem decode_eq : EodCases.DecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog 4 {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (BtiStep.ready_see form s ready)) certificate winner
  rw [exactCall]
{size_simp}
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by decide)
  have h_o0 : (encode x).extractLsb' 15 1 = {o0_bit}#1 := sliceOfMask (lo := 15) (len := 1) pinned (by decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by decide)
{bit_lemmas}
  change (if _ then _ else {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {{decide := true}}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, field_Rs, h_L, h_size, {hb_list},
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  let st := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decode_fn} _ _ _ _ _ _ _ st = (prog b x).run st
{exec_step}

noncomputable def spec : FormSpec form :=
  EodCases.spec prog [] ldstReads prog_reads encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  EodCases.spec_step decode_eq

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Exclusive.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
print(f"Generated {len(FORMS)} Exclusive Store forms")
