/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedAbort.Input
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Shape

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem access :
    @Eq.{1} ArmFull.AccessDescriptor
      IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.desc.fault.access
      IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.acc :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.access

theorem shape :
    IsaWitness.Std.Exception.TranslationFaultShape
      IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.desc.fault :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.shape

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape
