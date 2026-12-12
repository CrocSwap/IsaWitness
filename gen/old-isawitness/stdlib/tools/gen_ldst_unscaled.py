#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for all 9 LDAPUR*/STLUR* forms."""
import os, re
from pathlib import Path

from module_header import module_source as lean_module_source

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()
txt3 = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S03.lean").read()
rb3 = txt3[txt3.find("def routes"):txt3.find("noncomputable def actions")]
SEES3 = [int(m) for m in re.findall(r",\s*(\d+)⟩", rb3)]

# (ModName, form_name, kind, signed, shape, fixed_dsz, fixed_regsize_or_None, sites)
# shape: "sf" (32/64 via bit 30), "fixed", "opc0" (signed regsize 64/32 via bit 22)
FORMS = [
    ("LDAPUR",   "ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl", "load",  False, "sf",    None, None, [4401, 4402, 4403]),
    ("LDAPURB",  "ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",    "load",  False, "fixed", 8,    32,   [4404, 4405, 4406]),
    ("LDAPURH",  "ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",    "load",  False, "fixed", 16,   32,   [4407, 4408, 4409]),
    ("LDAPURSB", "ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",   "load",  True,  "opc0",  8,    None, [4410, 4411, 4412]),
    ("LDAPURSH", "ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",   "load",  True,  "opc0",  16,   None, [4413, 4414, 4415]),
    ("LDAPURSW", "ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",   "load",  True,  "fixed", 32,   64,   [4416, 4417, 4418]),
    ("STLUR",    "stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",  "store", False, "sf",    None, None, [4419, 4420, 4421]),
    ("STLURB",   "stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",     "store", False, "fixed", 8,    32,   [4422, 4423, 4424]),
    ("STLURH",   "stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl",     "store", False, "fixed", 16,   32,   [4425, 4426, 4427]),
]

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Ordered"
os.makedirs(OUT_DIR, exist_ok=True)

def field_lemma(name, lo, width):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = x.{name} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

for mod, form_name, kind, signed, shape, fixed_dsz, fixed_rsz, sites in FORMS:
    vals = re.findall(rf"«{form_name}» => (0x[0-9A-Fa-f]+)#32", INV)
    mask_hex, val_hex = vals[0], vals[1]
    val_int = int(val_hex, 16)
    see = int(re.search(rf"«{form_name}» => (\d+)\b", INV).group(1))
    arm_idx = SEES3.index(see)
    seg_len = len(SEES3)
    decode_fn = f"decode_{form_name}"
    signed_str = "true" if signed else "false"
    ks_str = f"[{sites[0]}, {sites[1]}, {sites[2]}]"

    # bits 11..10 are always 0#2
    size2 = (val_int >> 30) & 3
    opc2 = (val_int >> 22) & 3
    if shape == "sf":
        bit31 = (val_int >> 31) & 1
        mid9 = (val_int >> 21) & 0x1FF
        fields = [("sf", 30, 1), ("imm9", 12, 9), ("Rn", 5, 5), ("Rt", 0, 5)]
        encode_def = f"def encode (x : Fields) : BitVec 32 := {bit31}#1 +++ x.sf +++ {mid9}#9 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt"
        size_simp = f"""  have h_size : (encode x).extractLsb' 30 2 = {bit31}#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
        opc_simp = f"  have h_opc : (encode x).extractLsb' 22 2 = {opc2}#2 := sliceOfMask (lo := 22) (len := 2) pinned (by decide)"
    elif shape == "opc0":
        hi9 = (val_int >> 23) & 0x1FF
        fields = [("opc0", 22, 1), ("imm9", 12, 9), ("Rn", 5, 5), ("Rt", 0, 5)]
        encode_def = f"def encode (x : Fields) : BitVec 32 := {hi9}#9 +++ x.opc0 +++ 0#1 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt"
        size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"
        opc_simp = f"""  have h_opc : (encode x).extractLsb' 22 2 = 1#1 +++ x.opc0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
    else:
        hi11 = (val_int >> 21) & 0x7FF
        fields = [("imm9", 12, 9), ("Rn", 5, 5), ("Rt", 0, 5)]
        encode_def = f"def encode (x : Fields) : BitVec 32 := {hi11}#11 +++ x.imm9 +++ 0#2 +++ x.Rn +++ x.Rt"
        size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"
        opc_simp = f"  have h_opc : (encode x).extractLsb' 22 2 = {opc2}#2 := sliceOfMask (lo := 22) (len := 2) pinned (by decide)"

    fields_decl = "structure Fields where\n" + "\n".join(f"  {n} : BitVec {w}" for n, _, w in fields)
    field_lemmas = "\n\n".join(field_lemma(n, lo, w) for n, lo, w in fields)
    inj_lines = "\n".join(f"  have h_{n} := field_{n} x; rw [h, field_{n}] at h_{n}" for n, _, _ in fields)
    onto_wit = "⟨" + ", ".join(f"word.extractLsb' {lo} {w}" for _, lo, w in fields) + "⟩"
    memop_ctor = ".MemOp_LOAD" if kind == "load" else ".MemOp_STORE"

    if shape == "sf":
        aux_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32"
        body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl (dsz x) {memop_ctor} x.Rn.toNat (sign_extend x.imm9 64) false (dsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false"
        if kind == "load":
            prog_def = "def prog (x : Fields) : Prog := ldapurLoadProg (dsz x) (dsz x) false x.Rn x.Rt (sign_extend x.imm9 64)"
            reads_proof = "ldapurLoadProg_reads _ _ false x.Rn x.Rt _"
            exec_proof = """  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact ldapurLoad_run 32 32 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9 64) s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact ldapurLoad_run 64 64 false (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9 64) s hm"""
        else:
            prog_def = "def prog (x : Fields) : Prog := stlurStoreProg (dsz x) x.Rn x.Rt (sign_extend x.imm9 64)"
            reads_proof = "stlurStoreProg_reads _ x.Rn x.Rt _"
            exec_proof = """  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact stlurStore_run 32 (by decide) 32 x.Rn x.Rt (sign_extend x.imm9 64) s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, execSpec, prog, dsz, h1, ↓reduceIte]
    exact stlurStore_run 64 (by decide) 64 x.Rn x.Rt (sign_extend x.imm9 64) s hm"""
        case_split = "rcases hsf : x.sf.toNat with _ | _"
        case0_h = "have h0 : x.sf = 0#1 := by bv_omega"
        case1_h = "have h1 : x.sf = 1#1 := by bv_omega"
        case_var_def = "dsz"
    elif shape == "opc0":
        aux_fn = "def rsz (x : Fields) : Nat := if x.opc0 = 1#1 then 32 else 64"
        body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl {fixed_dsz} .MemOp_LOAD x.Rn.toNat (sign_extend x.imm9 64) false (rsz x) false true x.Rt.toNat (x.Rn.toNat != 31) false false"
        prog_def = f"def prog (x : Fields) : Prog := ldapurLoadProg {fixed_dsz} (rsz x) true x.Rn x.Rt (sign_extend x.imm9 64)"
        reads_proof = f"ldapurLoadProg_reads {fixed_dsz} _ true x.Rn x.Rt _"
        exec_proof = f"""  rcases hop : x.opc0.toNat with _ | _
  · have h0 : x.opc0 = 0#1 := by bv_omega
    simp only [body, execSpec, prog, rsz, h0, reduceCtorEq, ↓reduceIte]
    exact ldapurLoad_run {fixed_dsz} 64 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9 64) s hm
  · have h1 : x.opc0 = 1#1 := by bv_omega
    simp only [body, execSpec, prog, rsz, h1, ↓reduceIte]
    exact ldapurLoad_run {fixed_dsz} 32 true (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9 64) s hm"""
        case_split = "rcases hop : x.opc0.toNat with _ | _"
        case0_h = "have h0 : x.opc0 = 0#1 := by bv_omega"
        case1_h = "have h1 : x.opc0 = 1#1 := by bv_omega"
        case_var_def = "rsz"
    else:
        aux_fn = ""
        body_def = f"noncomputable def body (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl {fixed_dsz} {memop_ctor} x.Rn.toNat (sign_extend x.imm9 64) false {fixed_rsz} false {signed_str} x.Rt.toNat (x.Rn.toNat != 31) false false"
        if kind == "load":
            prog_def = f"def prog (x : Fields) : Prog := ldapurLoadProg {fixed_dsz} {fixed_rsz} {signed_str} x.Rn x.Rt (sign_extend x.imm9 64)"
            reads_proof = f"ldapurLoadProg_reads {fixed_dsz} {fixed_rsz} {signed_str} x.Rn x.Rt _"
            exec_proof = f"  exact ldapurLoad_run {fixed_dsz} {fixed_rsz} {signed_str} (by decide) (by decide) (by decide) x.Rn x.Rt (sign_extend x.imm9 64) s hm"
        else:
            prog_def = f"def prog (x : Fields) : Prog := stlurStoreProg {fixed_dsz} x.Rn x.Rt (sign_extend x.imm9 64)"
            reads_proof = f"stlurStoreProg_reads {fixed_dsz} x.Rn x.Rt _"
            exec_proof = f"  exact stlurStore_run {fixed_dsz} (by decide) {fixed_rsz} x.Rn x.Rt (sign_extend x.imm9 64) s hm"
        case_split = None

    dead_steps = f"""  unfold {decode_fn}
  dsimp only
  refine (bind_dead _ _ _ (bumpState {sites[0]} {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState {sites[1]} (bumpState {sites[0]} {{ s with regs := Register.SEE.set form.seeIndex s.regs }})) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl"""

    if case_split is not None:
        tail_dec = f"""  have h31 := int_bne31 x.Rn.toNat
  {case_split}
  · {case0_h}
    unfold body {case_var_def}; rw [h0]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 1]) == 0#1) = false := by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 0#1) 0]) == 1#1) = false := by decide
    simp (config := {{decide := true}}) only [ha1, ha0, h31, pure_bind, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState {ks_str} {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {{decide := true}}) only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · {case1_h}
    unfold body {case_var_def}; rw [h1]
    have ha1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 1]) == 0#1) = false := by decide
    have ha0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#1 +++ 1#1) 0]) == 1#1) = true := by decide
    simp (config := {{decide := true}}) only [ha1, ha0, h31, pure_bind, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq, Bool.true_and]
    refine (bind_dead _ _ _ (bumpsState {ks_str} {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    simp (config := {{decide := true}}) only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl"""
    else:
        tail_dec = f"""  have h31 := int_bne31 x.Rn.toNat
  simp (config := {{decide := true}}) only [h31, body, pure_bind, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.and_false, reduceCtorEq, BitVec.reduceAppend, BitVec.reduceBEq, Bool.true_and]
  refine (bind_dead _ _ _ (bumpsState {ks_str} {{ s with regs := Register.SEE.set form.seeIndex s.regs }}) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl"""

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.OrderedUnscaled

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_unscaled.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.OrderedUnscaled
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

{aux_fn}

{body_def}

{prog_def}

def execSpec : ExecSpec Fields where
  prog := prog
  reads := unscaledReads
  prog_reads := fun x => {reads_proof}
  bti_reads := btiReads_sub_unscaledReads

private theorem decode_eq : DecodeEq encode body form.seeIndex {ks_str} := by
  intro real _ x pc s ready
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog 3 {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
{size_simp}
{opc_simp}
  change {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, h_opc, h_size]
{dead_steps}
{tail_dec}

private theorem exec_eq : ExecEqM body execSpec := by
  intro x s hm
{exec_proof}

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec {ks_str} encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  MemStep.spec_step decode_eq exec_eq

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Ordered.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
print(f"Generated {len(FORMS)} LDAPUR*/STLUR* forms")
