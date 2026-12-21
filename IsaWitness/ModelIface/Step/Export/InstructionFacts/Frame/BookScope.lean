/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleExecuteFrames.Bookkeeping
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.BookScope

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.BookScope
set_option autoImplicit false

theorem cfgAt_Book :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] (s : IsaWitness.Std.State)
      (r : ArmFull.Regs) (va : BitVec (64 : Nat)),
      Eq.{1}
        (IsaWitness.Std.Translate.cfgAt
          (IsaWitness.Std.Kit.Closure.WKeep.W
            IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg r s)
          va)
        (IsaWitness.Std.Translate.cfgAt s va) :=
  @_root_.IsaWitness.Std.UserView.BookScope.cfgAt_Book

theorem inScope_Book :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {s : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg}
      (r : ArmFull.Regs),
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Translate.InScope
          (IsaWitness.Std.Kit.Closure.WKeep.W
            IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg r s)
          va acc c :=
  @_root_.IsaWitness.Std.UserView.BookScope.inScope_Book

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.BookScope
