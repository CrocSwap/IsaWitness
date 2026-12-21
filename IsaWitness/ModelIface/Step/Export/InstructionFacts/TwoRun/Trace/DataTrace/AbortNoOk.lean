/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0253
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AbortNoOk

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AbortNoOk
set_option autoImplicit false

theorem abort_noOk :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (va : BitVec (64 : Nat)) (f : ArmFull.FaultRecord)
      (s :
        Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
          Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
      (a : Unit)
      (t :
        Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
          Sail.ConcurrencyInterfaceV1.oracleChoiceSource),
      Ne.{1} (ArmFull.Functions.AArch64_Abort va f s) (EStateM.Result.ok.{0} a t) :=
  @_root_.IsaWitness.Std.Leak.abort_noOk

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AbortNoOk
