#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for all 6 single-register Exclusive Load forms."""
import os, re
from pathlib import Path

from module_header import module_source as lean_module_source

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()

txt4 = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S04.lean").read()
rb4 = txt4[txt4.find("def routes"):txt4.find("noncomputable def actions")]
SEES4 = [int(m) for m in re.findall(r",\s*(\d+)⟩", rb4)]

FORMS = [
    ("LDXR",   "ldxr_aarch64_instrs_memory_exclusive_single",   False, None),
    ("LDXRB",  "ldxrb_aarch64_instrs_memory_exclusive_single",  False, 8),
    ("LDXRH",  "ldxrh_aarch64_instrs_memory_exclusive_single",  False, 16),
    ("LDAXR",  "ldaxr_aarch64_instrs_memory_exclusive_single",  True,  None),
    ("LDAXRB", "ldaxrb_aarch64_instrs_memory_exclusive_single", True,  8),
    ("LDAXRH", "ldaxrh_aarch64_instrs_memory_exclusive_single", True,  16),
]

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Exclusive"
os.makedirs(OUT_DIR, exist_ok=True)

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

    if has_sf:
        bit31 = (val_int >> 31) & 1
        mid20 = (val_int >> 10) & 0xFFFFF
        fields_decl = "structure Fields where\n  sf : BitVec 1\n  Rn : BitVec 5\n  Rt : BitVec 5"
        encode_def = f"def encode (x : Fields) : BitVec 32 := {bit31}#1 +++ x.sf +++ {mid20}#20 +++ x.Rn +++ x.Rt"
        field_lemmas = """private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega"""
        inj_proof = """  have h_sf := field_sf x; rw [h, field_sf] at h_sf
  have h_Rn := field_Rn x; rw [h, field_Rn] at h_Rn
  have h_Rt := field_Rt x; rw [h, field_Rt] at h_Rt
  cases x; cases y; simp_all"""
        onto_wit = "⟨word.extractLsb' 30 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩"
        size_simp = f"""  have h_size : (encode x).extractLsb' 30 2 = {bit31}#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
        dsz_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32"
        body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_exclusive_single {ar_str} (dsz x) (dsz x) .MemOp_LOAD x.Rn.toNat false (dsz x) false false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)"
        prog_def = f"def prog (x : Fields) : Prog := exclLoadSingleProg {ar_str} (dsz x) (dsz x) x.Rn x.Rt"
        exec_proof = f"""  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact exclLoadSingle_run {ar_str} 32 32 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact exclLoadSingle_run {ar_str} 64 64 64 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s hm"""
        dec_unfold = f"""  unfold {decode_fn} body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl"""
    else:
        hi22 = (val_int >> 10) & 0x3FFFFF
        size2 = (val_int >> 30) & 3
        fields_decl = "structure Fields where\n  Rn : BitVec 5\n  Rt : BitVec 5"
        encode_def = f"def encode (x : Fields) : BitVec 32 := {hi22}#22 +++ x.Rn +++ x.Rt"
        field_lemmas = """private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega"""
        inj_proof = """  have h_Rn := field_Rn x; rw [h, field_Rn] at h_Rn
  have h_Rt := field_Rt x; rw [h, field_Rt] at h_Rt
  cases x; cases y; simp_all"""
        onto_wit = "⟨word.extractLsb' 5 5, word.extractLsb' 0 5⟩"
        size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"
        dsz_fn = ""
        body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_exclusive_single {ar_str} {fixed_dsz} {fixed_dsz} .MemOp_LOAD x.Rn.toNat false 32 false false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)"
        prog_def = f"def prog (x : Fields) : Prog := exclLoadSingleProg {ar_str} {fixed_dsz} 32 x.Rn x.Rt"
        exec_proof = f"  exact exclLoadSingle_run {ar_str} {fixed_dsz} {fixed_dsz} 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s hm"
        dec_unfold = f"""  unfold {decode_fn} body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl"""

    check_bits = [10, 11, 12, 13, 14, 16, 17, 18, 19, 20]
    bit_lemmas = "\n".join(
        f"  have hb{b} : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) {b}]) = 1#1 := bit_join1_eq_one {b} (by decide) (sliceOfMask (lo := {b}) (len := 1) pinned (by decide))"
        for b in check_bits
    )
    hb_list = ", ".join(f"hb{b}" for b in check_bits)

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.AtomicReads

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_excl_load.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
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
{inj_proof}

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

{body_def}

{prog_def}

def execSpec : ExecSpec Fields where
  prog := prog
  reads := ldstReads
  prog_reads := fun x => exclLoadSingleProg_reads {ar_str} _ _ x.Rn x.Rt
  bti_reads := btiReads_sub_ldstReads

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog 4 {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
{size_simp}
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by decide)
  have h_o0 : (encode x).extractLsb' 15 1 = {o0_bit}#1 := sliceOfMask (lo := 15) (len := 1) pinned (by decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by decide)
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by decide)
{bit_lemmas}
  change (if _ then _ else {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {{decide := true}}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs, h_L, h_size, {hb_list},
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
{dec_unfold}

private theorem exec_eq : ExecEqM body execSpec := by
  intro x s hm
{exec_proof}

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec [] encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  MemStep.spec_step decode_eq exec_eq

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Exclusive.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
print(f"Generated {len(FORMS)} Exclusive Load forms")
