/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ArithmeticBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarBitwiseNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarIntegerNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.GuardedScalarNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorArithmeticNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorLogicalNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorPermuteNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorTransferNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Attach model-error exclusion to the same scalar form, encoding, and clock sites used for BTT. -/
private theorem scalarArithmeticBranchForm_noModelError {context : State → Prop}
    (bti : BranchBtiScope context)
    {F : Type} (form : Form) (enc : F → BitVec 32) (sites : List Nat)
    (keeps : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      StepReady s → TakenBtiEdge
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (enc x)) s)
    (clean : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      Debug.Off s → TakenBtiEdge
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (enc x)) s) :
    (scalarArithmeticBranchForm bti form enc sites keeps).NoModelError := by
  intro real _ _ x s ready off latch configured _
  exact clean real x s ready off (bti sites s ready off latch configured)

local macro "scalar_noME " proof:term : tactic =>
  `(tactic| refine decodeRows_noME_cons (scalarArithmeticBranchForm_noModelError _ _ _ _ _
    (fun real _ x s ready off edge => ($proof (real := real) x s ready off).1 edge)) ?_)

private theorem vectorArithmeticBranchForm_noModelError {context : State → Prop}
    (bti : BranchBtiScope context) (simd : BranchAdvSimdScope context) {F : Type}
    (form : Form) (enc : F → BitVec 32) (sites : F → List Nat)
    (keeps : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      StepReady s → AdvSimdAccessEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      TakenBtiEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (enc x)) s)
    (clean : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      Debug.Off s → AdvSimdAccessEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      TakenBtiEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (enc x)) s) :
    (vectorArithmeticBranchForm bti simd form enc sites keeps).NoModelError := by
  intro real _ _ x s ready off latch configured _
  exact clean real x s ready off (simd (sites x) s ready off latch configured)
    (bti (sites x) s ready off latch configured)

local macro "vector_noME " proof:term : tactic =>
  `(tactic| refine decodeRows_noME_cons (vectorArithmeticBranchForm_noModelError _ _ _ _ _ _
    (fun real _ x s ready off access edge => $proof (real := real) x s ready off access edge)) ?_)

local macro "guarded_vector_noME " proof:term : tactic =>
  `(tactic| refine decodeRows_noME_cons (vectorArithmeticBranchForm_noModelError _ _ _ _ _ _
    (fun real _ x s ready off access edge => $proof (real := real) x s ready off (fun _ => access)
     edge)) ?_)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
/-- Every scalar and vector arithmetic row excludes internal model errors under the same prefix
    scope. -/
theorem arithmeticForms_noModelError {context : State → Prop}
    (bti : BranchBtiScope context) (simd : BranchAdvSimdScope context) :
    ∀ row ∈ arithmeticBranchForms bti simd, row.NoModelError := by
  unfold arithmeticBranchForms
  scalar_noME andImm_decodeOutcomes
  scalar_noME bfm_decodeOutcomes
  scalar_noME ubfm_decodeOutcomes
  scalar_noME andsImm_decodeOutcomes
  scalar_noME eorImm_decodeOutcomes
  scalar_noME orrImm_decodeOutcomes
  scalar_noME sbfm_decodeOutcomes
  scalar_noME sdiv_decodeOutcomes
  scalar_noME udiv_decodeOutcomes
  scalar_noME addImm_decodeOutcomes
  scalar_noME addsImm_decodeOutcomes
  scalar_noME subImm_decodeOutcomes
  scalar_noME subsImm_decodeOutcomes
  scalar_noME addShift_decodeOutcomes
  scalar_noME addsShift_decodeOutcomes
  scalar_noME subShift_decodeOutcomes
  scalar_noME subsShift_decodeOutcomes
  scalar_noME movk_decodeOutcomes
  scalar_noME movz_decodeOutcomes
  scalar_noME andShift_decodeOutcomes
  scalar_noME orrShift_decodeOutcomes
  scalar_noME madd_decodeOutcomes
  scalar_noME umaddl_decodeOutcomes
  scalar_noME andsShift_decodeOutcomes
  scalar_noME bicShift_decodeOutcomes
  scalar_noME bicsShift_decodeOutcomes
  scalar_noME eonShift_decodeOutcomes
  scalar_noME eorShift_decodeOutcomes
  scalar_noME ornShift_decodeOutcomes
  scalar_noME movn_decodeOutcomes
  scalar_noME rbit_decodeOutcomes
  scalar_noME rev_decodeOutcomes
  scalar_noME rev16_decodeOutcomes
  scalar_noME adcs_decodeOutcomes
  scalar_noME adc_decodeOutcomes
  scalar_noME sbc_decodeOutcomes
  scalar_noME sbcs_decodeOutcomes
  scalar_noME add_decodeOutcomes
  scalar_noME sub_decodeOutcomes
  scalar_noME subs_decodeOutcomes
  scalar_noME adr_decodeOutcomes
  scalar_noME adrp_decodeOutcomes
  scalar_noME ccmpImm_decodeOutcomes
  scalar_noME ccmpReg_decodeOutcomes
  scalar_noME csel_decodeOutcomes
  scalar_noME csinc_decodeOutcomes
  scalar_noME csinv_decodeOutcomes
  scalar_noME csneg_decodeOutcomes
  scalar_noME ccmnImm_decodeOutcomes
  scalar_noME extr_decodeOutcomes
  scalar_noME clz_decodeOutcomes
  scalar_noME msub_decodeOutcomes
  scalar_noME smulh_decodeOutcomes
  scalar_noME umulh_decodeOutcomes
  scalar_noME smaddl_decodeOutcomes
  scalar_noME umsubl_decodeOutcomes
  scalar_noME lslv_decodeOutcomes
  scalar_noME lsrv_decodeOutcomes
  scalar_noME asrv_decodeOutcomes
  scalar_noME rorv_decodeOutcomes
  vector_noME addVector_noME
  vector_noME addv_noME
  vector_noME cmeqReg_noME
  vector_noME cmeqZero_noME
  vector_noME cmgeZero_noME
  vector_noME cmhi_noME
  vector_noME cmltZero_noME
  vector_noME cnt_noME
  vector_noME umaxp_noME
  vector_noME xtn_noME
  vector_noME addpScalar_noME
  vector_noME addpVector_noME
  vector_noME cmgeZeroScalar_noME
  vector_noME cmhs_noME
  vector_noME rev32_noME
  vector_noME rev64_noME
  vector_noME saddl_noME
  vector_noME subVector_noME
  vector_noME uadalp_noME
  vector_noME uaddlp_noME
  vector_noME uaddw_noME
  vector_noME umaxv_noME
  vector_noME ushl_noME
  vector_noME andVector_noME
  vector_noME bicRegVector_noME
  vector_noME orrRegVector_noME
  vector_noME bifVector_noME
  vector_noME bitVector_noME
  vector_noME bslVector_noME
  vector_noME eorVector_noME
  vector_noME notVector_noME
  vector_noME uzp1_noME
  vector_noME ext_noME
  vector_noME zip1_noME
  vector_noME dupScalar_noME
  vector_noME dupGeneral_noME
  vector_noME insVector_noME
  vector_noME insGeneral_noME
  vector_noME dupVector_noME
  vector_noME tbl_noME
  vector_noME umov_noME
  guarded_vector_noME movi_noME
  guarded_vector_noME bicImmVector_noME
  vector_noME shlVector_noME
  vector_noME shrn_noME
  vector_noME sshll_noME
  vector_noME ushll_noME
  vector_noME ushrScalar_noME
  vector_noME ushrVector_noME
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
