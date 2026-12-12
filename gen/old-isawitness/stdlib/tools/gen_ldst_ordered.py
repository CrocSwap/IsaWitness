#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for Ordered & RCpc Load/Store forms."""
import os, re
from pathlib import Path

from module_header import module_source as lean_module_source

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()

def load_seg_sees(seg_idx):
    txt = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S0{seg_idx}.lean").read()
    rb = txt[txt.find("def routes"):txt.find("noncomputable def actions")]
    return [int(m) for m in re.findall(r",\s*(\d+)⟩", rb)]

SEGS = {3: load_seg_sees(3), 4: load_seg_sees(4)}

# (ModName, form_name, kind, limitedordered, fixed_dsz_or_None)
FORMS = [
    ("LDAR",   "ldar_aarch64_instrs_memory_ordered",        "load",  False, None),
    ("LDARB",  "ldarb_aarch64_instrs_memory_ordered",       "load",  False, 8),
    ("LDARH",  "ldarh_aarch64_instrs_memory_ordered",       "load",  False, 16),
    ("LDLAR",  "ldlar_aarch64_instrs_memory_ordered",       "load",  True,  None),
    ("LDLARB", "ldlarb_aarch64_instrs_memory_ordered",      "load",  True,  8),
    ("LDLARH", "ldlarh_aarch64_instrs_memory_ordered",      "load",  True,  16),
    ("STLR",   "stlr_aarch64_instrs_memory_ordered",        "store", False, None),
    ("STLRB",  "stlrb_aarch64_instrs_memory_ordered",       "store", False, 8),
    ("STLRH",  "stlrh_aarch64_instrs_memory_ordered",       "store", False, 16),
    ("STLLR",  "stllr_aarch64_instrs_memory_ordered",       "store", True,  None),
    ("STLLRB", "stllrb_aarch64_instrs_memory_ordered",      "store", True,  8),
    ("STLLRH", "stllrh_aarch64_instrs_memory_ordered",      "store", True,  16),
    ("LDAPR",  "ldapr_aarch64_instrs_memory_ordered_rcpc",  "rcpc",  False, None),
    ("LDAPRB", "ldaprb_aarch64_instrs_memory_ordered_rcpc", "rcpc",  False, 8),
    ("LDAPRH", "ldaprh_aarch64_instrs_memory_ordered_rcpc", "rcpc",  False, 16),
]

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Ordered"
os.makedirs(OUT_DIR, exist_ok=True)

for mod, form_name, kind, lor, fixed_dsz in FORMS:
    vals = re.findall(rf"«{form_name}» => (0x[0-9A-Fa-f]+)#32", INV)
    mask_hex, val_hex = vals[0], vals[1]
    val_int = int(val_hex, 16)
    see = int(re.search(rf"«{form_name}» => (\d+)\b", INV).group(1))
    seg = 3 if see in SEGS[3] else 4
    arm_idx = SEGS[seg].index(see)
    seg_len = len(SEGS[seg])
    decode_fn = f"decode_{form_name}"
    lor_str = "true" if lor else "false"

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

    check_bits = [16, 17, 18, 19, 20] if kind == "rcpc" else [10, 11, 12, 13, 14, 16, 17, 18, 19, 20]
    bit_lemmas = "\n".join(
        f"  have hb{b} : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) {b}]) = 1#1 := bit_join1_eq_one {b} (by decide) (sliceOfMask (lo := {b}) (len := 1) pinned (by decide))"
        for b in check_bits
    )
    hb_list = ", ".join(f"hb{b}" for b in check_bits)

    if kind == "rcpc":
        fixed_slices = "  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by decide)"
        call_change = f"  change (if _ then _ else {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 30 2)) _ = _"
        simp_slices = f"Sail.BitVec.slice, field_Rt, field_Rn, h_Rs, h_size, {hb_list}"
        if has_sf:
            dsz_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32"
            body_def = "noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_ordered_rcpc (dsz x) x.Rn.toNat 0 (dsz x) x.Rt.toNat (x.Rn.toNat != 31) false false"
            prog_def = "def prog (x : Fields) : Prog := rcpcLoadProg (dsz x) (dsz x) x.Rn x.Rt"
            exec_proof = """  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact rcpcLoad_run 32 32 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact rcpcLoad_run 64 64 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm"""
            dec_unfold = f"""  unfold {decode_fn} body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl"""
        else:
            dsz_fn = ""
            body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_ordered_rcpc {fixed_dsz} x.Rn.toNat 0 32 x.Rt.toNat (x.Rn.toNat != 31) false false"
            prog_def = f"def prog (x : Fields) : Prog := rcpcLoadProg {fixed_dsz} 32 x.Rn x.Rt"
            exec_proof = f"  exact rcpcLoad_run {fixed_dsz} 32 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm"
            dec_unfold = f"""  unfold {decode_fn} body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl"""
        reads_proof = "rcpcLoadProg_reads _ _ x.Rn x.Rt"
    else:
        o0_bit = 0 if lor else 1
        l_bit = 1 if kind == "load" else 0
        memop_ctor = ".MemOp_LOAD" if kind == "load" else ".MemOp_STORE"
        fixed_slices = (
            "  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by decide)\n"
            f"  have h_o0 : (encode x).extractLsb' 15 1 = {o0_bit}#1 := sliceOfMask (lo := 15) (len := 1) pinned (by decide)\n"
            "  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by decide)\n"
            f"  have h_L : (encode x).extractLsb' 22 1 = {l_bit}#1 := sliceOfMask (lo := 22) (len := 1) pinned (by decide)"
        )
        call_change = f"  change (if _ then _ else {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _"
        simp_slices = f"Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs, h_L, h_size, {hb_list}"
        if has_sf:
            dsz_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32"
            body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_ordered (dsz x) {lor_str} {memop_ctor} x.Rn.toNat 0 (dsz x) false x.Rt.toNat (x.Rn.toNat != 31) false"
            if kind == "load":
                prog_def = f"def prog (x : Fields) : Prog := orderedLoadProg (dsz x) (dsz x) {lor_str} x.Rn x.Rt"
                exec_proof = f"""  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact orderedLoad_run 32 32 (by decide) (by decide) (by decide) {lor_str} x.Rn x.Rt 0 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact orderedLoad_run 64 64 (by decide) (by decide) (by decide) {lor_str} x.Rn x.Rt 0 s hm"""
                reads_proof = f"orderedLoadProg_reads _ _ {lor_str} x.Rn x.Rt"
            else:
                prog_def = f"def prog (x : Fields) : Prog := orderedStoreProg (dsz x) {lor_str} x.Rn x.Rt 0"
                exec_proof = f"""  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact orderedStore_run 32 (by decide) {lor_str} x.Rn x.Rt 0 32 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact orderedStore_run 64 (by decide) {lor_str} x.Rn x.Rt 0 64 s hm"""
                reads_proof = f"orderedStoreProg_reads _ {lor_str} x.Rn x.Rt 0"
            dec_unfold = f"""  unfold {decode_fn} body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl"""
        else:
            dsz_fn = ""
            body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_ordered {fixed_dsz} {lor_str} {memop_ctor} x.Rn.toNat 0 32 false x.Rt.toNat (x.Rn.toNat != 31) false"
            if kind == "load":
                prog_def = f"def prog (x : Fields) : Prog := orderedLoadProg {fixed_dsz} 32 {lor_str} x.Rn x.Rt"
                exec_proof = f"  exact orderedLoad_run {fixed_dsz} 32 (by decide) (by decide) (by decide) {lor_str} x.Rn x.Rt 0 s hm"
                reads_proof = f"orderedLoadProg_reads {fixed_dsz} 32 {lor_str} x.Rn x.Rt"
            else:
                prog_def = f"def prog (x : Fields) : Prog := orderedStoreProg {fixed_dsz} {lor_str} x.Rn x.Rt 0"
                exec_proof = f"  exact orderedStore_run {fixed_dsz} (by decide) {lor_str} x.Rn x.Rt 0 32 s hm"
                reads_proof = f"orderedStoreProg_reads {fixed_dsz} {lor_str} x.Rn x.Rt 0"
            dec_unfold = f"""  unfold {decode_fn} body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl"""

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.AtomicReads

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_ordered.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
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
  prog_reads := fun x => {reads_proof}
  bti_reads := btiReads_sub_ldstReads

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by
    change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog {seg} {mask_hex}#32 {val_hex}#32 none {see} = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
{size_simp}
{fixed_slices}
{bit_lemmas}
{call_change}
  simp (config := {{decide := true}}) only [{simp_slices}, BitVec.reduceBEq, bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
{dec_unfold}

private theorem exec_eq : ExecEqM body execSpec := by
  intro x s hm
{exec_proof}

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec [] encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  MemStep.spec_step decode_eq exec_eq

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Ordered.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
    print(f"Wrote {mod}.lean")
