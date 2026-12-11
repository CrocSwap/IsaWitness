/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKits
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemSimdKits
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKits
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemSimdKits
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part00
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part01
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part02
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part03
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part04
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part05
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part06
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part07
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part08
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part09
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part10
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part11
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part12
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part13
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part14

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemRelease`: Full 85/85 `.explicitDataMem` release wiring

Wires all 85 `.explicitDataMem` release forms (62 GPR non-STXR + 21 ASIMD/FP + 2 `STXR`/`STLXR`)
keyed directly to `FormClassTable.releaseFormInputs` on `FormStepSoundOnV2`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- All 85 `.explicitDataMem` forms admitted in `FormClassTable.releaseFormInputs`. -/
def dataMemCycleCertifiedForms : List String := [
  "decode_cas_aarch64_instrs_memory_atomicops_cas_single",
  "decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb",
  "decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc",
  "decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb",
  "decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb",
  "decode_ldadd_aarch64_instrs_memory_atomicops_ld",
  "decode_ldar_aarch64_instrs_memory_ordered",
  "decode_ldarb_aarch64_instrs_memory_ordered",
  "decode_ldaxr_aarch64_instrs_memory_exclusive_single",
  "decode_ldclr_aarch64_instrs_memory_atomicops_ld",
  "decode_ldeor_aarch64_instrs_memory_atomicops_ld",
  "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset",
  "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx",
  "decode_ldp_gen_aarch64_instrs_memory_pair_general_offset",
  "decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx",
  "decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx",
  "decode_ldpsw_aarch64_instrs_memory_pair_general_offset",
  "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx",
  "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx",
  "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned",
  "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register",
  "decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register",
  "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldrb_reg_aarch64_instrs_memory_single_general_register",
  "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldrh_reg_aarch64_instrs_memory_single_general_register",
  "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldrsb_reg_aarch64_instrs_memory_single_general_register",
  "decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldrsh_reg_aarch64_instrs_memory_single_general_register",
  "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_ldrsw_reg_aarch64_instrs_memory_single_general_register",
  "decode_ldset_aarch64_instrs_memory_atomicops_ld",
  "decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal",
  "decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_ldxr_aarch64_instrs_memory_exclusive_single",
  "decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb",
  "decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc",
  "decode_stlr_aarch64_instrs_memory_ordered",
  "decode_stlrb_aarch64_instrs_memory_ordered",
  "decode_stlxr_aarch64_instrs_memory_exclusive_single",
  "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset",
  "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx",
  "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx",
  "decode_stp_gen_aarch64_instrs_memory_pair_general_offset",
  "decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx",
  "decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx",
  "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx",
  "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx",
  "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned",
  "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register",
  "decode_str_reg_gen_aarch64_instrs_memory_single_general_register",
  "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_strb_reg_aarch64_instrs_memory_single_general_register",
  "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx",
  "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx",
  "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned",
  "decode_strh_reg_aarch64_instrs_memory_single_general_register",
  "decode_stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal",
  "decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal",
  "decode_stxr_aarch64_instrs_memory_exclusive_single",
  "decode_swp_aarch64_instrs_memory_atomicops_swp"
]

theorem dataMemCycleCertifiedForms_length : dataMemCycleCertifiedForms.length = 85 := by decide

/-- Uniform release entry predicate for `.explicitDataMem` forms:
`DataMemFormEntry` on both states, plus `exclStoreObservedTrace` agreement for `STXR`/`STLXR`
on the decoded word's effective base address and access width. -/
def dataMemFormEntry (form : Form) (w : BitVec 32) (s1 s2 : State) : Prop :=
  DataMemFormEntry s1 ∧ DataMemFormEntry s2 ∧
  (form = Form.«stxr_aarch64_instrs_memory_exclusive_single» →
    ∀ x : Forms.LoadStore.Exclusive.STXR.Fields,
      Forms.LoadStore.Exclusive.STXR.encode x = w →
      exclStoreObservedTrace (exclBaseAddr x.Rn s1.regs) (dbytes (Forms.LoadStore.Exclusive.STXR.dsz x)) =
      exclStoreObservedTrace (exclBaseAddr x.Rn s2.regs) (dbytes (Forms.LoadStore.Exclusive.STXR.dsz x))) ∧
  (form = Form.«stlxr_aarch64_instrs_memory_exclusive_single» →
    ∀ x : Forms.LoadStore.Exclusive.STLXR.Fields,
      Forms.LoadStore.Exclusive.STLXR.encode x = w →
      exclStoreObservedTrace (exclBaseAddr x.Rn s1.regs) (dbytes (Forms.LoadStore.Exclusive.STLXR.dsz x)) =
      exclStoreObservedTrace (exclBaseAddr x.Rn s2.regs) (dbytes (Forms.LoadStore.Exclusive.STLXR.dsz x)))

private theorem FormStepSoundOnV2.mono {form : Form} {row : FormClassRow} {W : FormWitness form}
    {e1 e2 : W.spec.Fields → State → State → Prop}
    (h : FormStepSoundOnV2 row W e1) (himp : ∀ x s1 s2, e2 x s1 s2 → e1 x s1 s2) :
    FormStepSoundOnV2 row W e2 :=
  ⟨h.1, fun c hc real _ x D s1 s2 t1 t2 hr1 hr2 he => h.2 c hc real x D s1 s2 t1 t2 hr1 hr2 (himp x s1 s2 he)⟩

private theorem immediateProg_pair (mode : VectorImmediateMode) (load : Bool) (rt rn : BitVec 5)
    (imm : BitVec 9) (size : Option VectorTransferSize) :
    ProgPairV2 (Forms.SimdFpImmediate.immediateProg mode load rt rn imm size)
      (Forms.SimdFpImmediate.immediateProg mode load rt rn imm size) := by
  unfold Forms.SimdFpImmediate.immediateProg
  cases size with
  | none => exact pp_raise
  | some w => exact signedVectorProg_pair mode w load rn _ _

private theorem registerProg_pair (load : Bool) (rn rm rt : BitVec 5) (optionBits : BitVec 3)
    (scaleBit : BitVec 1) (size : Option VectorTransferSize) :
    ProgPairV2 (Forms.SimdFpRegister.registerProg load rn rm rt optionBits scaleBit size)
      (Forms.SimdFpRegister.registerProg load rn rm rt optionBits scaleBit size) := by
  unfold Forms.SimdFpRegister.registerProg
  split
  · exact pp_raise
  · split
    · exact pp_raise
    · exact registerVectorProg_pair _ load rn rm _ _ _

private theorem pairDecodeProg_pair (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5)
    (imm : BitVec 7) (opc : BitVec 2) (bti : Bool) :
    ProgPairV2 (Forms.SimdFpPair.pairDecodeProg mode rn rt rt2 imm opc bti)
      (Forms.SimdFpPair.pairDecodeProg mode rn rt rt2 imm opc bti) := by
  unfold Forms.SimdFpPair.pairDecodeProg
  cases Forms.SimdFpPair.pairSize opc with
  | none => exact pp_eodW bti pp_raise
  | some size =>
    refine pairOverlap_pair _ fun act => ?_
    cases act with
    | stop => exact pp_eodW bti pp_raise
    | undefined => exact pp_eodW bti pp_raise
    | transfer unk => exact pp_eodW bti (ldrVectorPairProg_pair mode size rn _ _ _ unk)

private theorem multipleProg_pair (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) :
    ProgPairV2 (Forms.SimdStructure.multipleProg load rt rn size q shape)
      (Forms.SimdStructure.multipleProg load rt rn size q shape) := by
  unfold Forms.SimdStructure.multipleProg
  cases shape with
  | none => exact pp_raise
  | some sh => exact structureProg_pair _ sh load rn _

private theorem exclStore_decodePrefix_pair (see : Int) (bti acqrel : Bool) (dsz : Nat)
    (Rn Rs Rt : BitVec 5) (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hobs : exclStoreObservedTrace (exclBaseAddr Rn s1.regs) (dbytes dsz) =
            exclStoreObservedTrace (exclBaseAddr Rn s2.regs) (dbytes dsz))
    (hent1 : DataMemFormEntry s1) (hent2 : DataMemFormEntry s2) (hlow : LowEq D s1 s2)
    (h1 : (BtiStep.decodePrefix see [] (ExclStoreCU.exclStoreCUProg bti acqrel dsz Rn Rs Rt)).run s1 = .ok () t1)
    (h2 : (BtiStep.decodePrefix see [] (ExclStoreCU.exclStoreCUProg bti acqrel dsz Rn Rs Rt)).run s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
    LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold BtiStep.decodePrefix BtiStep.bumps at h1 h2
  rw [Prog.run_setRegs] at h1 h2
  have hstep1 : DataMemStep s1 { s1 with regs := Register.SEE.set see s1.regs } :=
    .inr (.inr (.inl ⟨rfl, see, rfl⟩))
  have hstep2 : DataMemStep s2 { s2 with regs := Register.SEE.set see s2.regs } :=
    .inr (.inr (.inl ⟨rfl, see, rfl⟩))
  exact exclStoreCUProg_pair bti acqrel dsz Rn Rs Rt D
    { s1 with regs := Register.SEE.set see s1.regs }
    { s2 with regs := Register.SEE.set see s2.regs } t1 t2
    hobs
    (hent1.afterReach (.step hstep1 (.refl _)))
    (hent2.afterReach (.step hstep2 (.refl _)))
    (lowEq_see see hlow) h1 h2 hpub hva

private theorem stxr_formStepSoundOnV2 :
    FormStepSoundOnV2 (classifyForm Forms.LoadStore.Exclusive.STXR.witness)
      Forms.LoadStore.Exclusive.STXR.witness
      (fun x s1 s2 => dataMemFormEntry Form.«stxr_aarch64_instrs_memory_exclusive_single»
        (Forms.LoadStore.Exclusive.STXR.witness.spec.encode x) s1 s2) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 _ _ ⟨hent1, hent2, hstxr, _⟩ hlow h1 h2 hpub hva _ _
  have hobs := hstxr rfl x rfl
  change c ∈ EodCases.cases Forms.LoadStore.Exclusive.STXR.prog
    Form.«stxr_aarch64_instrs_memory_exclusive_single».seeIndex [] at hc
  rw [EodCases.cases] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact exclStore_decodePrefix_pair _ false false _ x.Rn x.Rs x.Rt D s1 s2 t1 t2 hobs hent1 hent2 hlow h1 h2 hpub hva
  rcases List.mem_cons.1 hc with rfl | hc
  · exact exclStore_decodePrefix_pair _ true false _ x.Rn x.Rs x.Rt D s1 s2 t1 t2 hobs hent1 hent2 hlow h1 h2 hpub hva
  cases hc

private theorem stlxr_formStepSoundOnV2 :
    FormStepSoundOnV2 (classifyForm Forms.LoadStore.Exclusive.STLXR.witness)
      Forms.LoadStore.Exclusive.STLXR.witness
      (fun x s1 s2 => dataMemFormEntry Form.«stlxr_aarch64_instrs_memory_exclusive_single»
        (Forms.LoadStore.Exclusive.STLXR.witness.spec.encode x) s1 s2) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 _ _ ⟨hent1, hent2, _, hstlxr⟩ hlow h1 h2 hpub hva _ _
  have hobs := hstlxr rfl x rfl
  change c ∈ EodCases.cases Forms.LoadStore.Exclusive.STLXR.prog
    Form.«stlxr_aarch64_instrs_memory_exclusive_single».seeIndex [] at hc
  rw [EodCases.cases] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact exclStore_decodePrefix_pair _ false true _ x.Rn x.Rs x.Rt D s1 s2 t1 t2 hobs hent1 hent2 hlow h1 h2 hpub hva
  rcases List.mem_cons.1 hc with rfl | hc
  · exact exclStore_decodePrefix_pair _ true true _ x.Rn x.Rs x.Rt D s1 s2 t1 t2 hobs hent1 hent2 hlow h1 h2 hpub hva
  cases hc

private theorem dataMemCertifiedPart00 :
    ∀ entry ∈ projectionInputs00, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs00 at hmem
  simp only [inputs00Chunk00, inputs00Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

private theorem dataMemCertifiedPart01 :
    ∀ entry ∈ projectionInputs01, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs01 at hmem
  simp only [inputs01Chunk00, inputs01Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

private theorem dataMemCertifiedPart02 :
    ∀ entry ∈ projectionInputs02, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs02 at hmem
  simp only [inputs02Chunk00, inputs02Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.CAS.witness _ _ rfl fun _ => featGuardProg_pair .FEAT_LSE (casSingleProg_pair _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)

private theorem dataMemCertifiedPart03 :
    ∀ entry ∈ projectionInputs03, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs03 at hmem
  simp only [inputs03Chunk00, inputs03Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

private theorem dataMemCertifiedPart04 :
    ∀ entry ∈ projectionInputs04, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs04 at hmem
  simp only [inputs04Chunk00, inputs04Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

private theorem dataMemCertifiedPart05 :
    ∀ entry ∈ projectionInputs05, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs05 at hmem
  simp only [inputs05Chunk00, inputs05Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.Ld1.witness _ _ rfl fun _ => multipleProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.exec]; unfold IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.program; split; exact pp_raise; exact structurePostProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdStructure.Ld1Lane.exec]; unfold IsaWitness.Std.Forms.SimdStructure.Ld1Lane.program; split; exact pp_raise; exact singleStructureProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.Ld2.witness _ _ rfl fun _ => multipleProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.LDADD.witness _ _ rfl fun _ _ => lseBumpEodProg_pair _ _ (atomicLdProg_pair _ _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness _ _ rfl fun _ => orderedLoadProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness _ _ rfl fun _ => orderedLoadProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness _ _ rfl fun _ => exclLoadSingleProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR.witness _ _ rfl fun _ _ => lseBumpEodProg_pair _ _ (atomicLdProg_pair _ _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR.witness _ _ rfl fun _ _ => lseBumpEodProg_pair _ _ (atomicLdProg_pair _ _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness _ _ rfl fun _ _ => pairDecodeProg_pair _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩

private theorem dataMemCertifiedPart06 :
    ∀ entry ∈ projectionInputs06, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs06 at hmem
  simp only [inputs06Chunk00, inputs06Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness _ _ rfl fun _ _ => pairDecodeProg_pair _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdpOffset.witness _ _ rfl fun _ _ => pairOverlapLD_pair _ _ _ _ fun _ _ _ => pairLoadProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdpPost.witness _ _ rfl fun _ _ => pairOverlapLD_pair _ _ _ _ fun _ _ _ => pairLoadProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdpPre.witness _ _ rfl fun _ _ => pairOverlapLD_pair _ _ _ _ fun _ _ _ => pairLoadProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness _ _ rfl fun _ _ => pairOverlapLD_pair _ _ _ _ fun _ _ _ => pairLoadProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.exec]; unfold IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.program; split; exact pp_raise; exact ldrVectorUProg_pair _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness _ _ rfl fun _ => registerProg_pair _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrbImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩

private theorem dataMemCertifiedPart07 :
    ∀ entry ∈ projectionInputs07, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs07 at hmem
  simp only [inputs07Chunk00, inputs07Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrbReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrhReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrsbImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrsbReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrshImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrshReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrswImmU.witness _ _ rfl fun _ => loadUProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.LdrswReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regLoadProg_pair _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩

private theorem dataMemCertifiedPart08 :
    ∀ entry ∈ projectionInputs08, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs08 at hmem
  simp only [inputs08Chunk00, inputs08Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.LDSET.witness _ _ rfl fun _ _ => lseBumpEodProg_pair _ _ (atomicLdProg_pair _ _ _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ldur.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ldurb.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ldurh.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ldursh.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ldursw.witness _ _ rfl fun _ _ => wbOverlapLD_pair _ _ fun _ _ => loadProg_pair _ _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness _ _ rfl fun _ => exclLoadSingleProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)

private theorem dataMemCertifiedPart09 :
    ∀ entry ∈ projectionInputs09, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs09 at hmem
  simp only [inputs09Chunk00, inputs09Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

private theorem dataMemCertifiedPart10 :
    ∀ entry ∈ projectionInputs10, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs10 at hmem
  simp only [inputs10Chunk00, inputs10Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.St1.witness _ _ rfl fun _ => multipleProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdStructure.St1LanePost.exec]; unfold IsaWitness.Std.Forms.SimdStructure.St1LanePost.program; split; exact pp_raise; exact singleStructureProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness _ _ rfl fun _ => orderedStoreProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness _ _ rfl fun _ => orderedStoreProg_pair _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact stlxr_formStepSoundOnV2
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdFpPair.StpOffset.exec]; unfold IsaWitness.Std.Forms.SimdFpPair.StpOffset.program; split; exact pp_raise; exact strVectorPairProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩

private theorem dataMemCertifiedPart11 :
    ∀ entry ∈ projectionInputs11, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs11 at hmem
  simp only [inputs11Chunk00, inputs11Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpPair.StpPost.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdFpPair.StpPost.exec]; unfold IsaWitness.Std.Forms.SimdFpPair.StpPost.program; split; exact pp_raise; exact strVectorPairProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpPair.StpPre.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdFpPair.StpPre.exec]; unfold IsaWitness.Std.Forms.SimdFpPair.StpPre.program; split; exact pp_raise; exact strVectorPairProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StpOffset.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => pairStoreProg_pair _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StpPost.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => pairStoreProg_pair _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StpPre.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => pairStoreProg_pair _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness _ _ rfl fun _ => by dsimp only [IsaWitness.Std.Forms.SimdFpUnsigned.Str.exec]; unfold IsaWitness.Std.Forms.SimdFpUnsigned.Str.program; split; exact pp_raise; exact strVectorUProg_pair _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrImmPost.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrImmPre.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrImmU.witness _ _ rfl fun _ => storeUProg_pair _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpRegister.Str.witness _ _ rfl fun _ => registerProg_pair _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regStoreProg_pair _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrbImmU.witness _ _ rfl fun _ => storeUProg_pair _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩

private theorem dataMemCertifiedPart12 :
    ∀ entry ∈ projectionInputs12, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs12 at hmem
  simp only [inputs12Chunk00, inputs12Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrbReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regStoreProg_pair _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrhImmU.witness _ _ rfl fun _ => storeUProg_pair _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.StrhReg.witness _ _ rfl fun _ _ => regDecode_pair _ _ _ (regStoreProg_pair _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness _ _ rfl fun _ => immediateProg_pair _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Stur.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Sturb.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact (eodCases_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Sturh.witness _ _ rfl fun _ _ => wbOverlapST_pair _ _ fun _ => storeProg_pair _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact stxr_formStepSoundOnV2
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)

private theorem dataMemCertifiedPart13 :
    ∀ entry ∈ projectionInputs13, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs13 at hmem
  simp only [inputs13Chunk00, inputs13Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact (btiStep_formStepSoundOnV2 IsaWitness.Std.Forms.LoadStore.Atomic.SWP.witness _ _ rfl fun _ => featGuardProg_pair .FEAT_LSE (swpSingleProg_pair _ _ _ _ _ _ _)).mono fun _ _ _ h => ⟨h.1, h.2.1⟩
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)
  · exact absurd hcert (by decide)

private theorem dataMemCertifiedPart14 :
    ∀ entry ∈ projectionInputs14, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry hmem hcert
  unfold projectionInputs14 at hmem
  simp only [inputs14Chunk00, inputs14Chunk01, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hcert (by decide)

/-- Main release lookup theorem: every `.explicitDataMem` form in `FormClassTable.releaseFormInputs`
(85/85: 62 GPR non-STXR + 21 ASIMD/FP + 2 `STXR`/`STLXR`) satisfies `FormStepSoundOnV2`
under `dataMemFormEntry`. -/
theorem dataMemCycleCertified_lookup :
    ∀ entry ∈ releaseFormInputs, entry.1.name ∈ dataMemCycleCertifiedForms →
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun x s1 s2 => dataMemFormEntry entry.1 (entry.2.val.spec.encode x) s1 s2) := by
  intro entry admitted
  simp only [releaseFormInputs_eq, List.mem_append, or_assoc] at admitted
  rcases admitted with part00 | part01 | part02 | part03 | part04 | part05 | part06 | part07 | part08 | part09 | part10 | part11 | part12 | part13 | part14
  · exact dataMemCertifiedPart00 entry part00
  · exact dataMemCertifiedPart01 entry part01
  · exact dataMemCertifiedPart02 entry part02
  · exact dataMemCertifiedPart03 entry part03
  · exact dataMemCertifiedPart04 entry part04
  · exact dataMemCertifiedPart05 entry part05
  · exact dataMemCertifiedPart06 entry part06
  · exact dataMemCertifiedPart07 entry part07
  · exact dataMemCertifiedPart08 entry part08
  · exact dataMemCertifiedPart09 entry part09
  · exact dataMemCertifiedPart10 entry part10
  · exact dataMemCertifiedPart11 entry part11
  · exact dataMemCertifiedPart12 entry part12
  · exact dataMemCertifiedPart13 entry part13
  · exact dataMemCertifiedPart14 entry part14

set_option maxRecDepth 20000 in
theorem dataMemCycleCertifiedForms_nodup : dataMemCycleCertifiedForms.Nodup := by decide


end IsaWitness.Std.Leak
end
