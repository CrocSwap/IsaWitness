/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkAllE
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false

/-- The returned-fault statuses the stage-1 walk may produce. -/
def AllowedStatus (f : FaultRecord) : Prop :=
  f.statuscode = .Fault_None ∨ f.statuscode = .Fault_Translation ∨ f.statuscode =
    .Fault_AddressSize ∨
    f.statuscode = .Fault_AccessFlag ∨ f.statuscode = .Fault_Permission ∨ f.statuscode =
      .Fault_Alignment

/-- Fault fields the walk must keep, plus an allowed status. -/
def ShapeOK (acc : AccessDescriptor) (f : FaultRecord) : Prop :=
  f.access = acc ∧ f.secondstage = false ∧ f.gpcf.gpf = .GPCF_None ∧ AllowedStatus f

/-- A level in 0..3. -/
def LevelOK (level : Int) : Prop := 0 ≤ level ∧ level ≤ 3

/-- What every early return of the walk must satisfy. -/
def WalkGoal (acc : AccessDescriptor) {N : Nat} (r : FaultRecord × AddressDescriptor × TTWState ×
  BitVec N) : Prop :=
  ShapeOK acc r.1 ∧ LevelOK r.1.level

/-- The walk snapshot keeps the TLB-modelling switch. -/
theorem tlb_of_snapshot {s base : State} (h : walkSnapshot s = walkSnapshot base) :
    Register.__tlb_enabled.get s.regs = Register.__tlb_enabled.get base.regs := by
  have := congrArg (fun r : Regs => Register.__tlb_enabled.get r) h
  simpa [walkSnapshot, walkWrites, Footprint.restore, Loc.copy] using this

/-- The walk snapshot keeps every implemented-feature bit. -/
theorem feature_of_snapshot {s base : State} (h : walkSnapshot s = walkSnapshot base) (f : Feature)
  :
    featureAt s.regs f = featureAt base.regs f := by
  have := congrArg (fun r : Regs => featureAt r f) h
  simpa [walkSnapshot, walkWrites, Footprint.restore, Loc.copy, featureAt] using this

theorem allS_readTlb {base : State} (tlb : Register.__tlb_enabled.get base.regs = false) :
    AllS base (· = false) (readReg Register.__tlb_enabled) := by
  intro s hs v t hr
  have hrun : (readReg Register.__tlb_enabled : SailM Bool) s = .ok (Register.__tlb_enabled.get
    s.regs) s := rfl
  rw [hrun] at hr
  cases hr
  exact ⟨hs, (tlb_of_snapshot hs).trans tlb⟩

theorem allS_haveRME {base : State} (rme : featureAt base.regs .FEAT_RME = false) :
    AllS base (· = false) (HaveRME ()) := by
  intro s hs v t hr
  unfold HaveRME at hr
  rw [Exception.isFeatureImplemented_run] at hr
  cases hr
  exact ⟨hs, (feature_of_snapshot hs _).trans rme⟩

end IsaWitness.Std.UserView.Decode.CacheWalk
