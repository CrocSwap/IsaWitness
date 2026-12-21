/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FaultCutCompose

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.FaultCutCompose
set_option autoImplicit false

theorem accBytes_split :
    ∀ (l1 l2 : List.{0} (Prod.{0, 0} Bool (Prod.{0, 0} (BitVec (64 : Nat)) Nat))),
      Eq.{1} (IsaWitness.Std.Leak.accBytes (HAppend.hAppend.{0, 0, 0} l1 l2))
        (HAppend.hAppend.{0, 0, 0} (IsaWitness.Std.Leak.accBytes l1)
          (IsaWitness.Std.Leak.accBytes l2)) :=
  @_root_.IsaWitness.Std.Leak.accBytes_split

theorem lastWrite_split :
    ∀ (W1 W2 : List.{0} (Prod.{0, 0} (BitVec (64 : Nat)) (BitVec (8 : Nat))))
      (q : BitVec (64 : Nat)),
      Eq.{1} (IsaWitness.Std.ByteLog.lastWrite (HAppend.hAppend.{0, 0, 0} W1 W2) q)
        (Option.or.{0} (IsaWitness.Std.ByteLog.lastWrite W2 q)
          (IsaWitness.Std.ByteLog.lastWrite W1 q)) :=
  @_root_.IsaWitness.Std.Leak.lastWrite_split

theorem writeVAs_split :
    ∀ (a b : List.{0} IsaWitness.Std.Leak.VByte),
      Eq.{1} (IsaWitness.Std.Leak.writeVAs (HAppend.hAppend.{0, 0, 0} a b))
        (HAppend.hAppend.{0, 0, 0} (IsaWitness.Std.Leak.writeVAs a)
          (IsaWitness.Std.Leak.writeVAs b)) :=
  @_root_.IsaWitness.Std.Leak.writeVAs_split

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.FaultCutCompose
