/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusiveMonitor
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Exception

namespace IsaWitness.Std.Mem.ExclusiveMonitor
set_option autoImplicit false

/-- The flag is written before the model checks the load monitor address. -/
def StepInt.monitorSetState (s : State) : State :=
  {s with regs := Register.__ExclusiveMonitorSet.set true s.regs}

def StepInt.monitorAccess (op : MemOp) (s : State) : AccessDescriptor :=
  accExLDST0 op false false (adDraw s) s.regs

private theorem monitorCheck_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {op : MemOp} {c : Cfg} {α : Type} {next : AddressDescriptor → SailM α} {Q : α → State → Prop}
    (scope : InScope s va (StepInt.monitorAccess op s) c) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (entry : DataAbortEntry s (StepInt.monitorAccess op s))
    (continuation : ∀ cut, Frame s cut → ∀ ad u,
      AArch64_TranslateAddress va (StepInt.monitorAccess op s)
        (IsAligned__1 va n) n cut = .ok ad u →
      (IsFault ad = true → TranslationFaultShape ad.fault ∧
        ad.fault.access = StepInt.monitorAccess op s) →
      u.regs = s.regs →
      NormalOrTaken (next ad) u Q) :
    NormalOrTaken (addressCheck op va n next) s Q := by
  let acc := StepInt.monitorAccess op s
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  unfold addressCheck
  have mk := createAccDescExLDST_run op false false s scope.execEL0 scope.noA32 scope.aa64el0
      security scope.aarch64
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨acc, _, mk, rfl, rfl⟩ : Runs _ s
    (fun a t => a = acc ∧ t = skipState (accSites s.regs) (bumpState 769 s)))) ?_
  intro a atDescriptor ⟨descriptor, final⟩
  subst a
  subst atDescriptor
  let prepared := skipState (accSites s.regs) (bumpState 769 s)
  have frame : Frame s prepared := (Store.frame_bump 769 s).trans (frame_skip _ _)
  have gate := exclusiveAtomicAlignment_run (va := va) (n := n) scope.execEL0 scope.noA32
      scope.aa64el0
    memory gpr rfl noLs64 rfl bound frame
  refine normalOrTaken_bind (normalOrTaken_of_run gate) fun fault cut ⟨_, effect⟩ => ?_
  have atCut := frame.trans effect
  cases fault
  · simp only [Bool.false_eq_true, ite_false]
    have atTranslation := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad, u, translated, _, _, _, _, walk, _, faultABI⟩ :=
      translateAddress_with_fault_shape atTranslation (IsAligned__1 va n) n
    have leafRegs :
        (leafBase acc (translate c (memOf cut) (accessOf acc (IsAligned__1 va n)) va) cut).regs =
            cut.regs :=
      by
      unfold leafBase
      split
      · rw [regsAt_data (by rw [gpr]; rfl)]
      · rfl
    have same : u.regs = s.regs := walk.1.trans (leafRegs.trans atCut.1)
    refine normalOrTaken_bind (normalOrTaken_of_run
      (⟨ad, u, translated, rfl,
        rfl⟩ : Runs _ cut fun a t => a = ad ∧ t = u)) fun checked actual ⟨eqDesc, eqState⟩ => ?_
    subst checked
    subst actual
    exact continuation cut atCut ad u translated faultABI same
  · have atEntry : DataAbortEntry cut acc := by
      intro address record before shape access regs
      exact entry address record before shape access (regs.trans atCut.1)
    obtain ⟨final, taken⟩ := alignmentAbort_taken acc va noLs64 atEntry
    refine .inr ⟨final, ?_⟩
    simp only [ite_true]
    change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
    rw [EStateM.bind, taken]

theorem setExclusive_normal_or_fault {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    (scope : InScope (StepInt.monitorSetState s) va
      (StepInt.monitorAccess .MemOp_LOAD (StepInt.monitorSetState s)) c)
    (memory : MemPremises (StepInt.monitorSetState s))
        (security : SecurityEncodingValid (StepInt.monitorSetState s).regs)
    (bound : n ≤ 16)
    (entry : DataAbortEntry (StepInt.monitorSetState s)
      (StepInt.monitorAccess .MemOp_LOAD (StepInt.monitorSetState s))) :
    (∃ t, AArch64_SetExclusiveMonitors va n s = .ok () t ∧
      t.regs = (StepInt.monitorSetState s).regs) ∨
      ∃ t, AArch64_SetExclusiveMonitors va n s = .error (.User (.Error_ExceptionTaken ())) t := by
  rw [setExclusiveMonitors_run, setMonitor]
  have wrote : writeReg Register.__ExclusiveMonitorSet true s =
      .ok () (StepInt.monitorSetState s) := rfl
  simp only [bind_okS wrote]
  have actual := monitorCheck_normal_or_fault
    (next := fun _ => pure ()) (Q := fun _ t => t.regs = (StepInt.monitorSetState s).regs)
    scope memory security bound entry
    (fun _ _ _ _ _ _ same => normalOrTaken_of_run (Runs.pure same))
  rcases actual with ⟨value, t, returned, same⟩ | fault
  · cases value
    exact .inl ⟨t, returned, same⟩
  · exact .inr fault


theorem exclusivePass_normal_or_fault {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    (scope : InScope s va (StepInt.monitorAccess .MemOp_STORE s) c) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (entry : DataAbortEntry s (StepInt.monitorAccess .MemOp_STORE s)) :
    (∃ b t, AArch64_ExclusiveMonitorsPass va n s = .ok b t ∧ t.regs = s.regs) ∨
      ∃ t, AArch64_ExclusiveMonitorsPass va n s = .error (.User (.Error_ExceptionTaken ())) t := by
  rw [exclusiveMonitorsPass_run]
  change NormalOrTaken (addressCheck .MemOp_STORE va n _) s _
  refine monitorCheck_normal_or_fault scope memory security bound entry ?_
  intro _ _ ad u _ abi same
  cases fault : IsFault ad
  · simp only [Bool.false_eq_true, ite_false]
    apply normalOrTaken_of_run
    change ∃ bit t, passAt ad u = .ok bit t ∧ t.regs = s.regs
    rw [passAt_run]
    dsimp only
    by_cases enabled : (oracleChoiceSource.chooseAt .bool (nextLabel 1680 u) u.choiceState &&
        ad.memattrs.shareability != .Shareability_NSH) = true
    · rw [ite_eq_left enabled]
      exact ⟨_, _, rfl, (bump_regs _ _).trans ((bump_regs _ _).trans same)⟩
    · rw [ite_eq_right enabled]
      exact ⟨_, _, rfl, (bump_regs _ _).trans same⟩
  · obtain ⟨shape, access⟩ := abi fault
    obtain ⟨final, taken⟩ := entry va ad.fault u shape access same
    exact .inr ⟨final, by simp only [ite_true, bind, EStateM.bind, taken]⟩

end IsaWitness.Std.Mem.ExclusiveMonitor
end
