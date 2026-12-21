/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1197
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Cycle.Interface.UserDataTraceV2
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedAbortCut

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedAbortCut
set_option autoImplicit false

theorem single_store_abortV3 :
    ∀ {H : IsaWitness.Std.UserView.Handler} {s f t g : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {n : Nat} {a : ArmFull.AccessDescriptor}
      {w : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))}
      {op : IsaWitness.Std.State → IsaWitness.Std.Call Unit} {cont : Unit → IsaWitness.Std.Prog},
      Or (Eq.{2} (op f) (IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.write va n a w)))
          (Or
            (Exists.{1} fun (pair : Bool) =>
              Eq.{2} (op f)
                (IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.writeP va n a pair w)))
            (Exists.{1} fun (pair : Bool) =>
              Exists.{1} fun (hi : Bool) =>
                Eq.{2} (op f)
                  (IsaWitness.Std.Call.mem (IsaWitness.Std.Mem.Call.writePO va n a pair hi w)))) →
        Eq.{1} (H (op f) f) (EStateM.Result.ok.{0} Unit.unit g) →
          Eq.{1} ((op s).run s)
              (EStateM.Result.error.{0}
                (Sail.Error.User (ArmFull.exception.Error_ExceptionTaken Unit.unit)) t) →
            IsaWitness.Std.Leak.MemAbortCut s t
                (List.cons.{0} (Prod.mk.{0, 0} Bool.true (Prod.mk.{0, 0} va n)) List.nil.{0})
                (0 : Nat) List.nil.{0} →
              IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => H)
                (fun {α : Type} => IsaWitness.Std.Leak.plainAccsR)
                (fun {α : Type} => IsaWitness.Std.Leak.plainWritesR)
                (IsaWitness.Std.Prog.call op cont) s f :=
  @_root_.IsaWitness.Std.Leak.CutCoupled.single_store_abortV3

theorem byteWrites_zero :
    ∀ (va : BitVec (64 : Nat)) {m : Nat} (v : BitVec m),
      Eq.{1} (IsaWitness.Std.ByteLog.byteWrites va v (0 : Nat)) List.nil.{0} :=
  @_root_.IsaWitness.Std.Leak.byteWrites_zero

theorem mem_read_error :
    ∀ {va : BitVec (64 : Nat)} {n : Nat} {a : ArmFull.AccessDescriptor}
      {s z : IsaWitness.Std.State} {e : Sail.Error ArmFull.exception},
      IsaWitness.Std.Leak.SizeOK n →
        Eq.{1} (ArmFull.Functions.Mem_read__2 va n a Bool.false Bool.false s)
            (EStateM.Result.error.{0} e z) →
          Eq.{1} (ArmFull.Functions.Mem_read va n a s) (EStateM.Result.error.{0} e z) :=
  @_root_.IsaWitness.Std.Leak.mem_read_error

theorem zero_abortCutV3 :
    ∀ {s t : IsaWitness.Std.State} {w : Bool} {va : BitVec (64 : Nat)} {n : Nat},
      LT.lt.{0} (0 : Nat) n →
        IsaWitness.Std.Leak.EventsPrefix s t →
          Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
              List.nil.{0} →
            (∀ (q : BitVec (64 : Nat)),
                LT.lt.{0} q.toNat (HPow.hPow.{0, 0, 0} (2 : Nat) (55 : Nat)) →
                  ∀ (b : BitVec (8 : Nat)),
                    Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? t q) (Option.some.{0} b) →
                      Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? s q) (Option.some.{0} b)) →
              And
                (IsaWitness.Std.Leak.MemAbortCut s t
                  (List.cons.{0} (Prod.mk.{0, 0} w (Prod.mk.{0, 0} va n)) List.nil.{0}) (0 : Nat)
                  List.nil.{0})
                (And
                  (IsaWitness.Std.Leak.MemFaultCutV3 s t
                    (List.cons.{0} (Prod.mk.{0, 0} w (Prod.mk.{0, 0} va n)) List.nil.{0}) (0 : Nat)
                    List.nil.{0})
                  (IsaWitness.Std.Cycle.Proof.NoSveDataEventsV2
                    (IsaWitness.Std.Leak.eventDelta s t))) :=
  @_root_.IsaWitness.Std.Leak.zero_abortCutV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedAbortCut
