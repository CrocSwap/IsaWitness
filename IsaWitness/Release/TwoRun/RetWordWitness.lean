/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetFrameKeep
public import IsaWitness.Release.TwoRun.RetWord
public import IsaWitness.Release.TwoRun.DecodeNoErrRetWitness
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.ModelIface.Step.Export.GprsScope

/-! # `Release.TwoRun.RetWordWitness`: D2049 witnesses for E-ret

At the CT0 example state `stK k` (`LtbCt0Witness`) the readiness base `RetBase` holds, and after
the step-start `SEE` reset it holds with `SEE = -1`, so the start label `I ∧ R` of `retWord_spair`
(with `I := RetBase`, `R := SEE = -1`) is met. At the card's word 34, `RET X30` (`0xd65f03c0`,
`retX`), the decode from that state returns normally, the return is a `RetFrame` step
(`ret_decode_run_flat`), and the record's `keep` carries `RetBase` to it (`retWord_nonvacuous`):
every field of the record is used along a real run. Instances: the closed ones (`SveV1Closed`).
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Release.Export.LtbCt0Witness IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Std.UserView (StepReady)
namespace IsaWitness.Release.TwoRun.RetWordWitness
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
set_option autoImplicit false
set_option maxRecDepth 20000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

theorem retBase_stK (k : Bool) : RetBase (stK k) :=
  have h := retDecodeNoErr_nonvacuous k
  ⟨h.2.1, (retR_nonvacuous k).2.2, h.1.implementationParameters, h.1.census⟩

/-- The step-start state of the example. -/
noncomputable def st0 (k : Bool) : State :=
  { stK k with regs := Register.SEE.set (-1) (stK k).regs }

theorem see_st0 (k : Bool) : Register.SEE.get (st0 k).regs = -1 := by
  dsimp only [st0]; rfl

theorem retBase_st0 (k : Bool) : RetBase (st0 k) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hm : (st0 k).mem = (stK k).mem := by dsimp only [st0]
  have hr : StepReady (st0 k) := by
    dsimp only [st0]
    exact IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See (stK k) (-1) (retBase_stK k).1
  have hf : Footprint.restore retFp (stK k).regs (st0 k).regs = (stK k).regs := by
    dsimp only [st0]
    exact RestoreComposeMono.Facts.restore_frame_mono
      (A := [.bInt .SEE]) (by decide)
      (IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore (-1) (stK k).regs)
  exact retBase_stepInv.keep (stK k) (st0 k) (retBase_stK k) (And.intro hm (And.intro hr hf))

/-- E-ret at word 34: the record at the base, the start label met at `st0 k`, and the decode of
`RET X30` from it returns normally to a `RetFrame` step that keeps `RetBase`. -/
theorem retWord_nonvacuous {real : Type} [SailReal real] [SailReal.Laws real] (k : Bool)
    (pc : Int) :
    RetStepInv RetBase ∧ (RetBase (st0 k) ∧ Register.SEE.get (st0 k).regs = -1) ∧
      ∃ t, (__DecodeA64 (real := real) pc 0xd65f03c0#32 : SailM Unit) (st0 k) = .ok () t ∧
        RetFrame (st0 k) t ∧ RetBase t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hb := retBase_st0 k
  have hu : UserReady Impl.Forms.Branch.RET.form (st0 k) :=
    retBase_stepInv.userReady hb (see_st0 k)
  have hbf := IsaWitness.Release.TwoRun.btiFault_of_btype
    (see := Impl.Forms.Branch.RET.form.seeIndex) hb.2.1.1.1
  obtain ⟨t, ht⟩ := IsaWitness.Release.TwoRun.ret_decode_ok_ready (real := real) retX pc hu hbf
    hb.1 hb.2.1.1.2
  have hf := ret_decode_run_flat retX pc hu hbf hb.1 hb.2.1.1.2 ht
  rw [retX_encode] at ht
  exact ⟨retBase_stepInv, ⟨hb, see_st0 k⟩, t, ht, hf, retBase_stepInv.keep _ _ hb hf⟩

end IsaWitness.Release.TwoRun.RetWordWitness
