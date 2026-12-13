/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.BranchBodyReady
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem branchDecode_btt {F real : Type} [SailReal real]
    {form : Form} {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : RangedBtiStep.DecodeEq encode body form sites)
    (x : F) (s : State)
    (ordinary : ∀ t, t.regs.FeatureImpl = s.regs.FeatureImpl →
      ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ∃ u, body x t = .ok () u ∧ CycleExecReady u)
    (ready : UserReady form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have afterRegs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ sites
  have seeReady := cycleExecReady_see s form.seeIndex ((cycleExecReady_iff s).2 ⟨step, security⟩)
  have afterReady := cycleExecReady_sameRegs afterRegs seeReady
  have features : after.regs.FeatureImpl = s.regs.FeatureImpl := by rw [afterRegs]; rfl
  obtain ⟨t, actual, readyFinal⟩ := ordinary after features cfg afterReady
  rcases decodeA64_bti_outcome_at x s ready (dispatch real x _ s ready) with ⟨_, normal⟩ |
      ⟨enabled, fault, thrown⟩
  · have raw := normal.trans actual
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
        by
      rw [raw]
      trivial
    have ran := (decodeExecute_eq_of_noSee (encode x) s step.off clean).trans raw
    intro _
    rw [ran]
    exact ((cycleExecReady_iff t).1 readyFinal).1.btt
  · have taken := (takenBtiEdge_iff after).1
        takenBti enabled fault
    obtain ⟨e, u, actual, noSee⟩ := taken
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User e) u := by rw [thrown, EStateM.bind, actual]
    have ran := (decodeExecute_eq_of_noSee (encode x) s step.off (raw.symm ▸ noSee)).trans raw
    have afterEL0 : AtEL0 after := by unfold AtEL0; rw [afterRegs]; exact ⟨step.user.el0, step.btt⟩
    have checked := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits after) after
        afterEL0 cfg.aarch64
    rw [actual] at checked
    exact keepsBtt_of_a64EL0OK (ran.symm ▸ checked)

theorem b_btt {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady B.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set B.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (B.encode x)) s :=
  branchDecode_btt B.decode_eq x s
    (fun t _ cfg phase => b_body_ready x t cfg phase) ready step takenBti security

theorem bcond_btt {real : Type} [SailReal real] (x : BCond.Fields) (s : State)
    (ready : UserReady BCond.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set BCond.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BCond.encode x)) s :=
  branchDecode_btt BCond.decode_eq x s
    (fun t _ cfg phase => cond_body_ready x t cfg phase) ready step takenBti security

theorem cbz_btt {real : Type} [SailReal real] (x : CBZ.Fields) (s : State)
    (ready : UserReady CBZ.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set CBZ.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CBZ.encode x)) s :=
  branchDecode_btt CBZ.decode_eq x s
    (fun t _ cfg phase => by rw [CBZ.exec_eq x t cfg]; exact compare_body_ready true x.sf x.Rt x.imm19 t cfg phase) ready step takenBti security

theorem cbnz_btt {real : Type} [SailReal real] (x : CBNZ.Fields) (s : State)
    (ready : UserReady CBNZ.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set CBNZ.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CBNZ.encode x)) s :=
  branchDecode_btt CBNZ.decode_eq x s
    (fun t _ cfg phase => by rw [CBNZ.exec_eq x t cfg]; exact compare_body_ready false x.sf x.Rt x.imm19 t cfg phase) ready step takenBti security

theorem tbz_btt {real : Type} [SailReal real] (x : TBZ.Fields) (s : State)
    (ready : UserReady TBZ.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set TBZ.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (TBZ.encode x)) s :=
  branchDecode_btt TBZ.decode_eq x s
    (fun t _ cfg phase => by rw [TBZ.exec_eq x t cfg]; exact bitTest_body_ready 0#1 x.b5 x.b40 x.Rt x.imm14 t cfg phase) ready step takenBti security

theorem tbnz_btt {real : Type} [SailReal real] (x : TBNZ.Fields) (s : State)
    (ready : UserReady TBNZ.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set TBNZ.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (TBNZ.encode x)) s :=
  branchDecode_btt TBNZ.decode_eq x s
    (fun t _ cfg phase => by rw [TBNZ.exec_eq x t cfg]; exact bitTest_body_ready 1#1 x.b5 x.b40 x.Rt x.imm14 t cfg phase) ready step takenBti security

theorem bl_btt {real : Type} [SailReal real] (x : BitVec 26) (s : State)
    (ready : UserReady BL.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set BL.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) (gcs : featureAt s.regs .FEAT_GCS = false) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BL.encode x)) s :=
  branchDecode_btt BL.decode_eq x s
    (fun t features cfg phase => bl_body_ready x t cfg phase
     ((featureAt_congr features .FEAT_GCS).trans gcs)) ready step takenBti security

theorem br_btt {real : Type} [SailReal real] (x : BR.Fields) (s : State)
    (ready : UserReady BR.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [4007] {s with regs := Register.SEE.set BR.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BR.encode x)) s :=
  branchDecode_btt BR.decode_eq x s
    (fun t _ cfg phase => br_body_ready x t cfg phase) ready step takenBti security

theorem blr_btt {real : Type} [SailReal real] (x : BLR.Fields) (s : State)
    (ready : UserReady BLR.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [4005] {s with regs := Register.SEE.set BLR.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) (gcs : featureAt s.regs .FEAT_GCS = false) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BLR.encode x)) s :=
  branchDecode_btt BLR.decode_eq x s
    (fun t features cfg phase => blr_body_ready x t cfg phase
     ((featureAt_congr features .FEAT_GCS).trans gcs)) ready step takenBti security

theorem ret_btt {real : Type} [SailReal real] (x : RET.Fields) (s : State)
    (ready : UserReady RET.form s) (step : StepReady s)
    (takenBti : TakenBtiEdge
      (BtiStep.bumpsState [4009] {s with regs := Register.SEE.set RET.form.seeIndex s.regs}))
    (security : NonSecureCycle s.regs) (gcs : featureAt s.regs .FEAT_GCS = false) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (RET.encode x)) s :=
  branchDecode_btt RET.decode_eq x s
    (fun t features cfg phase => ret_body_ready x t cfg phase
     ((featureAt_congr features .FEAT_GCS).trans gcs)) ready step takenBti security

end IsaWitness.Std.UserView.Decode
end
