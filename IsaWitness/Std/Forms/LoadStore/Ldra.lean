/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.LdstSegments
public import IsaWitness.Std.Kit.LoadStore.Ldra
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Base.Inventory
public import IsaWitness.Std.Forms.LoadStore.Ldra.Defs
import all IsaWitness.Std.Forms.LoadStore.Ldra.Defs

@[expose] public section

/-! LDRAA / LDRAB (`M` selects key A or B): a 64-bit load from a data address authenticated with modifier zero,
offset `SignExtend(S:imm9) << 3`, pre-indexed writeback when `W` (FEAT_PAuth). The decode is UNDEFINED without
the feature; otherwise the execute is `ldra_run`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.Ldra

private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_M (x : Fields) : (encode x).extractLsb' 23 1 = x.M := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_S (x : Fields) : (encode x).extractLsb' 22 1 = x.S := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_W (x : Fields) : (encode x).extractLsb' 11 1 = x.W := by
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
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFF200400#32 = 0xF8200400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_M := field_M x; rw [h, field_M] at h_M
  have h_S := field_S x; rw [h, field_S] at h_S
  have h_imm9 := field_imm9 x; rw [h, field_imm9] at h_imm9
  have h_W := field_W x; rw [h, field_W] at h_W
  have h_Rn := field_Rn x; rw [h, field_Rn] at h_Rn
  have h_Rt := field_Rt x; rw [h, field_Rt] at h_Rt
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) : ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 23 1, word.extractLsb' 22 1, word.extractLsb' 12 9, word.extractLsb' 11 1,
    word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xFF200400#32 = 0xF8200400#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 667
    (decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9 x.S x.M 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF200400#32 = 0xF8200400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨19, by change 19 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 667) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFF200400#32 0xF8200400#32 none 667 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 667 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1)
    (Sail.BitVec.slice (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1)
    (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 667 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_W, field_imm9, field_S, field_M, field_size]

private theorem decodeBody (x : Fields) (t : State) :
    decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9 x.S x.M 0b11#2 t =
      if featureAt t.regs .FEAT_PAuth = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM Unit)) t := by
  unfold decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac
  cases hf : featureAt t.regs .FEAT_PAuth <;>
    simp (config := {decide := true}) only [HavePACExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
      execBody, offset, keyA, wb, tc, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or, Bool.false_or,
      Bool.or_false, Bool.or_true, bne_self_eq_false] <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 667 s.regs }
  have hm : MemReady t := hm0
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, Prog.run_test]
  change _ = if featureAt t.regs .FEAT_PAuth = true then
    (EodCases.eodW b (ldraProg x.Rn x.Rt (offset x) (keyA x) (wb x) (tc x))).run t else (EodCases.eodW b undef).run t
  change decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9 x.S x.M 0b11#2
    t = _
  rw [decodeBody]
  cases featureAt t.regs .FEAT_PAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact EodCases.eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    exact EodCases.eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (ldra_run x.Rn x.Rt (offset x) (keyA x) (wb x) (tc x) _ hm)

theorem D_reads (b : Bool) (x : Fields) : (D b x).Reads ldstReads :=
  .test (fun s s' h => by simp only [featureAt_congr (sysEq_of_agree h).feat])
    (EodCases.eodW_reads ldstReads_bti b (ldraProg_reads _ _ _ _ _ _))
    (EodCases.eodW_reads ldstReads_bti b (.raise fun _ _ _ => rfl))

noncomputable def spec : FormSpec form :=
  EodCases.spec D [] ldstReads D_reads encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  EodEffectsA.effects D [] ldstReads D_reads encode fun b x =>
    ⟨.test (eodWA_fx b (ldraProg_fx _ _ _ _ _ _)).w (eodWA_fx b (raiseA_fx _)).w,
     .test (eodWA_fx b (ldraProg_fx _ _ _ _ _ _)).c (eodWA_fx b (raiseA_fx _)).c,
     .test (eodWA_fx b (ldraProg_fx _ _ _ _ _ _)).k (eodWA_fx b (raiseA_fx _)).k⟩

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end IsaWitness.Std.Forms.LoadStore.Ldra
