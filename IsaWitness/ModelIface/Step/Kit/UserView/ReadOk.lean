/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Successful plain and pair reads keep the execution configuration
    (Kit `source_success_projection_frame`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView

/-- The execution configuration a consumer continuing after a read relies on. -/
def readCfg (s : IsaWitness.Std.State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.PSTATE.SM, s.regs.FeatureImpl, s.regs.VariantImplemented,
    Register.__max_implemented_sveveclen.get s.regs, Register.__max_implemented_smeveclen.get
        s.regs,
    Register.SCR_EL3.get s.regs, Register.HCR_EL2.get s.regs)

theorem readCfg_occ (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves readCfg
        (PreSail.occLabel site : SailM ChoiceLabel) :=
      by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memRead_readCfg :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) => Mem_read va size acc) using readCfg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memReadP_readCfg :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool) => Mem_read__1 va
   size acc ispair)
  using readCfg


open IsaWitness.Std IsaWitness.Std.ReadyBtiStep in
/-- `ExecutionConfig` depends only on `readCfg`. -/
theorem execConfig_of_readCfg {s t : State} (h : readCfg t = readCfg s)
    (hc : ExecutionConfig s.regs) :
    ExecutionConfig t.regs := by
  simp only [readCfg, Prod.mk.injEq] at h
  obtain ⟨he, hn, -, hf, -, hsve, hsme, -, -⟩ := h
  have hfa : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hf]
  obtain ⟨h0, h1, h2, ⟨h3, h4, h5⟩, ⟨hv, hs⟩⟩ := hc
  refine ⟨he ▸ h0, hn ▸ h1, (hfa _).symm ▸ h2, ⟨(hfa _).symm ▸ h3, (hfa _).symm ▸ h4,
                                                (hfa _).symm ▸ h5⟩, ?_, ?_⟩
  · simpa only [maximumNonStreamingVectorLength, hfa, hsve, hsme] using hv
  · intro hsme'; rw [hsme]; exact hs ((hfa _) ▸ hsme')

open IsaWitness.Std IsaWitness.Std.ReadyBtiStep in
/-- **A successful plain or pair read keeps `ExecutionConfig`** (for `SimdReg.writeV_run` after
    `Mem_read`). -/
theorem read_ok_execConfig {α : Type} (c : Call α) (hk : c.kind = .read ∨ c.kind = .readP)
    (s : State) (v : α)
    (t : State) (hrun : (c.run : SailM α) s = .ok v t) (hc : ExecutionConfig s.regs) :
        ExecutionConfig t.regs :=
      by
  cases c with
  | mem m =>
    cases m with
    | read va size acc => exact execConfig_of_readCfg (memRead_readCfg va size acc s v t hrun) hc
    | readP va size acc p => exact execConfig_of_readCfg (memReadP_readCfg va size acc p s v t
                                                          hrun) hc
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Std.UserView
