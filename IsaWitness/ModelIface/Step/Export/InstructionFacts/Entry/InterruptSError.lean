/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0606
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Entry.Internal.InterruptSError

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Entry.InterruptSError
set_option autoImplicit false

theorem a64PendingInterrupts_btt :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {req : ArmFull.InterruptReq}
      {s t : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.BttNotReset s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
            Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
                (EStateM.Result.error.{0}
                  (Sail.Error.User (ArmFull.exception.Error_ExceptionTaken Unit.unit)) t) →
              IsaWitness.Std.UserView.BttNotReset t.regs :=
  @_root_.IsaWitness.Std.UserView.a64PendingInterrupts_btt

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Entry.InterruptSError
