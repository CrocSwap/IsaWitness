/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CutUniqueV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutUniqueV3
set_option autoImplicit false

theorem cut_unique :
    ∀ {s t : IsaWitness.Std.State}
      {L : List.{0} (Prod.{0, 0} Bool (Prod.{0, 0} (BitVec (64 : Nat)) Nat))} {n m : Nat}
      {W V : List.{0} (Prod.{0, 0} (BitVec (64 : Nat)) (BitVec (8 : Nat)))},
      List.Nodup.{0} (IsaWitness.Std.Leak.accBytes L) →
        IsaWitness.Std.Leak.MemFaultCutV3 s t L n W →
          IsaWitness.Std.Leak.MemFaultCutV3 s t L m V → Eq.{1} n m :=
  @_root_.IsaWitness.Std.Leak.MemFaultCutV3.cut_unique

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutUniqueV3
