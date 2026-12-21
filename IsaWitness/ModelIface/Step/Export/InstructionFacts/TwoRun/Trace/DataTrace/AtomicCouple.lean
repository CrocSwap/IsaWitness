/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.AtomicWriteLog.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicCouple

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicCouple
set_option autoImplicit false

theorem coupleCAS :
    ∀ {H : IsaWitness.Std.UserView.Handler} {s f t g : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {n : Nat} {acc : ArmFull.AccessDescriptor}
      {cmp op old : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n)}
      {k : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n) → IsaWitness.Std.Prog},
      Eq.{1} acc.modop ArmFull.MemAtomicOp.MemAtomicOp_CAS →
        Eq.{1} ((IsaWitness.Std.Mem.Call.atomic va cmp op acc).run s)
            (EStateM.Result.ok.{0} old t) →
          Eq.{1} (H (IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.atomic va cmp op acc)) f)
              (EStateM.Result.ok.{0} old g) →
            ite.{1} (Eq.{1} cmp old)
                (have L :=
                  List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n))
                    (List.cons.{0} (Prod.mk.{0, 0} Bool.true (Prod.mk.{0, 0} va n)) List.nil.{0});
                IsaWitness.Std.Leak.MemFaultCutV3 s t L
                  (List.length.{0} (IsaWitness.Std.Leak.accBytes L))
                  (IsaWitness.Std.ByteLog.byteWrites va op n))
                (have L :=
                  List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n)) List.nil.{0};
                IsaWitness.Std.Leak.MemFaultCutV3 s t L
                  (List.length.{0} (IsaWitness.Std.Leak.accBytes L)) List.nil.{0}) →
              IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => H)
                  (fun {α : Type} => IsaWitness.Std.Leak.plainAccsR)
                  (fun {α : Type} => IsaWitness.Std.Leak.atomicWritesR) (k old) t g →
                IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => H)
                  (fun {α : Type} => IsaWitness.Std.Leak.plainAccsR)
                  (fun {α : Type} => IsaWitness.Std.Leak.atomicWritesR)
                  (IsaWitness.Std.Prog.call
                    (fun (x : IsaWitness.Std.State) =>
                      IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.atomic va cmp op acc))
                    k)
                  s f :=
  @_root_.IsaWitness.Std.Leak.TypedMem.coupleCAS

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicCouple
