/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutV3
set_option autoImplicit false

theorem toV3 :
    ∀ {s t : IsaWitness.Std.State}
      {L : List.{0} (Prod.{0, 0} Bool (Prod.{0, 0} (BitVec (64 : Nat)) Nat))} {n : Nat}
      {Wr : List.{0} (Prod.{0, 0} (BitVec (64 : Nat)) (BitVec (8 : Nat)))},
      IsaWitness.Std.Leak.MemAbortCut s t L n Wr →
        IsaWitness.Std.Leak.NoSveData s t →
          And (IsaWitness.Std.Leak.MemFaultCutV3 s t L n Wr)
            (LT.lt.{0} n (List.length.{0} (IsaWitness.Std.Leak.accBytes L))) :=
  @_root_.IsaWitness.Std.Leak.MemAbortCut.toV3

theorem bytesV3_of_bytes :
    ∀ {s t : IsaWitness.Std.State} {P : IsaWitness.Std.Leak.VByte → Prop},
      IsaWitness.Std.Leak.NoSveData s t →
        (∀ (b : IsaWitness.Std.Leak.VByte),
            Iff (Membership.mem.{0, 0} (IsaWitness.Std.Leak.runBytes s t) b) (P b)) →
          ∀ (b : IsaWitness.Std.Leak.VByte),
            Iff (Membership.mem.{0, 0} (IsaWitness.Std.Leak.runBytesV3 s t) b) (P b) :=
  @_root_.IsaWitness.Std.Leak.bytesV3_of_bytes

theorem runBytesV3_eq :
    ∀ {s t : IsaWitness.Std.State},
      IsaWitness.Std.Leak.NoSveData s t →
        Eq.{1} (IsaWitness.Std.Leak.runBytesV3 s t) (IsaWitness.Std.Leak.runBytes s t) :=
  @_root_.IsaWitness.Std.Leak.runBytesV3_eq

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.OrderedCutV3
