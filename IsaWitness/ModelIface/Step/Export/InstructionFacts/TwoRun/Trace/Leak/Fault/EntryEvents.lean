/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0246
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Fault.EntryEvents
set_option autoImplicit false

theorem takeException_events :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (el : BitVec (2 : Nat))
      (rec : ArmFull.ExceptionRecord) (ret : BitVec (64 : Nat)) (off : Int)
      (s t : IsaWitness.Std.State),
      IsaWitness.Std.Exception.Iesb.EntryCtx el s →
        IsaWitness.Std.Exception.CatchQuiet s →
          ∀ (e : ArmFull.exception),
            Eq.{1} (ArmFull.Functions.AArch64_TakeException el rec ret off s)
                (EStateM.Result.error.{0} (Sail.Error.User e) t) →
              Eq.{1} t.events s.events :=
  @_root_.IsaWitness.Std.Exception.takeException_events

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Fault.EntryEvents
