/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.BranchTargetEntry
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorHandler
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException


public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- The taken BTI path uses the exact shared exception-entry producer. Its
architectural outcome is ExceptionTaken, which cannot request a SEE retry. -/
theorem branchTargetException_taken_of_entryNoME (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs)
    (entryNoME : ∀ before, Drive.Same s before → ∀ record : ExceptionRecord,
      record.exceptype = .Exception_BranchTarget →
      NoME (AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) before) :
    ∃ after, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) after
      := by
  have routed := branchTargetException_handoff va s user.el0 user.noAArch32Above.2.2
  obtain ⟨_, before, ⟨record, kind, rfl⟩, frame, outcome⟩ := routed
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have safe := entryNoME before frame record kind
  cases entered : AArch64_TakeException target record s.regs._PC 0 before with
  | ok value after => exact False.elim (takeException_noOk target record s.regs._PC 0 before value
    after entered)
  | error error after =>
    obtain ⟨architectural, rfl⟩ := noME_iff.1 safe error after entered
    have classified := (takeException_user_eq target record s.regs._PC 0 before architectural after
      (by rw [frame.1]; exact nonReset) (by rw [frame.1]; exact user.aarch64) entered).1
    exact ⟨after, outcome.trans (by rw [entered, classified])⟩

/-- The same source handoff rules out SError even before entry NoME is proved. -/
theorem branchTargetException_noSError (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (AArch64_BranchTargetException va) s := by
  obtain ⟨action, before, ⟨record, _, exactCall⟩, frame, outcome⟩ :=
    branchTargetException_handoff va s user.el0 user.noAArch32Above.2.2
  refine noSError_of_a64ExceptionHandoff ?_ nonReset user.aarch64
  exact ⟨action, before, ⟨_, record, _, _, exactCall⟩, frame, outcome⟩

/-- Every architectural exception on the actual A64 branch-target handoff is
ExceptionTaken. A model error also cannot request the decoder's SEE retry. -/
theorem branchTargetException_noSee (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs) :
    NoSee (AArch64_BranchTargetException va s) := by
  obtain ⟨_, before, ⟨record, _, rfl⟩, frame, actual⟩ :=
    Exception.branchTargetException_handoff va s user.el0 user.noAArch32Above.2.2
  let target := Exception.undefTarget (Regime.el2Enabled s).1 ((Register.HCR_EL2.get
    s.regs).getLsbD 27)
  change AArch64_BranchTargetException va s = AArch64_TakeException target record s.regs._PC 0
    before at actual
  rw [actual]
  cases observed : AArch64_TakeException target record s.regs._PC 0 before with
  | ok value final => trivial
  | error error final =>
    cases error with
    | User e =>
      have classified := (takeException_user_eq target record s.regs._PC 0 before e final
        (frame.1 ▸ nonReset) (frame.1 ▸ user.aarch64) observed).1
      rw [classified]
      rfl
    | _ => trivial


end IsaWitness.Std.UserView.Decode
end
