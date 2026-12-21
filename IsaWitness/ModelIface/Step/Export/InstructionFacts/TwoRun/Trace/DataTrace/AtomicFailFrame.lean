/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.UserDataTraceV2
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.AtomicFailFrame.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicFailFrame

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicFailFrame
set_option autoImplicit false

theorem atomicCmpFail_cas_eq :
    ∀ {k : Nat} {op : ArmFull.MemAtomicOp} {cmp : BitVec k},
      Eq.{1} op ArmFull.MemAtomicOp.MemAtomicOp_CAS →
        Eq.{1} (IsaWitness.Std.Leak.TypedMem.atomicCmpFail op cmp cmp) Bool.false :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomicCmpFail_cas_eq

theorem atomicCmpFail_cas_ne :
    ∀ {k : Nat} {op : ArmFull.MemAtomicOp} {cmp old : BitVec k},
      Eq.{1} op ArmFull.MemAtomicOp.MemAtomicOp_CAS →
        Ne.{1} cmp old → Eq.{1} (IsaWitness.Std.Leak.TypedMem.atomicCmpFail op cmp old) Bool.true :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomicCmpFail_cas_ne

theorem atomicCmpFail_eq_result :
    ∀ {k : Nat} (op : ArmFull.MemAtomicOp) (old cmp operand : BitVec k),
      Eq.{1} (IsaWitness.Std.Leak.TypedMem.atomicCmpFail op cmp old)
        (Prod.fst.{0, 0} (IsaWitness.Std.Mem.Store.Atomic.result op old cmp operand)) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomicCmpFail_eq_result

theorem atomicFail_cutV3_of_trace :
    ∀ {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {n : Nat},
      IsaWitness.Std.Leak.EventsPrefix s t →
        Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
            (List.cons.{0}
              (Prod.mk.{0, 0} (Option.some.{0} va.toNat) (Prod.mk.{0, 0} n Bool.false))
              List.nil.{0}) →
          Eq.{1} (IsaWitness.Std.Leak.dataVATraceV2 (IsaWitness.Std.Leak.eventDelta s t))
              (List.cons.{0}
                (Prod.mk.{0, 0} (Option.some.{0} va.toNat) (Prod.mk.{0, 0} n Bool.false))
                List.nil.{0}) →
            (∀ (q : BitVec (64 : Nat)),
                LT.lt.{0} q.toNat (HPow.hPow.{0, 0, 0} (2 : Nat) (55 : Nat)) →
                  ∀ (b : BitVec (8 : Nat)),
                    Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? t q) (Option.some.{0} b) →
                      Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? s q) (Option.some.{0} b)) →
              And
                (IsaWitness.Std.Leak.MemFaultCutV3 s t
                  (List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n)) List.nil.{0})
                  (List.length.{0}
                    (IsaWitness.Std.Leak.accBytes
                      (List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n))
                        List.nil.{0})))
                  List.nil.{0})
                (IsaWitness.Std.Cycle.Proof.NoSveDataEventsV2 (IsaWitness.Std.Leak.eventDelta s t)) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomicFail_cutV3_of_trace

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicFailFrame
