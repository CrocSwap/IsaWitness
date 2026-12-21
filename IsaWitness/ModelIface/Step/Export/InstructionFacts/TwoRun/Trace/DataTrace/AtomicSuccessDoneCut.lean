/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicSuccessDoneCut

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicSuccessDoneCut
set_option autoImplicit false

theorem atomic_write_done :
    ∀ {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {n : Nat}
      {v : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n)},
      LE.le.{0} (HAdd.hAdd.{0, 0, 0} va.toNat n) (HPow.hPow.{0, 0, 0} (2 : Nat) (55 : Nat)) →
        IsaWitness.Std.Leak.EventsPrefix s t →
          Eq.{1} (IsaWitness.Std.Leak.runBytesV3 s t) (IsaWitness.Std.Leak.runBytes s t) →
            (∀ (b : IsaWitness.Std.Leak.VByte),
                Iff (Membership.mem.{0, 0} (IsaWitness.Std.Leak.runBytesV3 s t) b)
                  (Membership.mem.{0, 0}
                    (IsaWitness.Std.Leak.accBytes
                      (List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n))
                        (List.cons.{0} (Prod.mk.{0, 0} Bool.true (Prod.mk.{0, 0} va n))
                          List.nil.{0})))
                    b)) →
              (∀ (q : BitVec (64 : Nat)),
                  LT.lt.{0} q.toNat (HPow.hPow.{0, 0, 0} (2 : Nat) (55 : Nat)) →
                    ∀ (b : BitVec (8 : Nat)),
                      Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? t q) (Option.some.{0} b) →
                        ite.{1}
                          (And (LE.le.{0} va.toNat q.toNat)
                            (LT.lt.{0} q.toNat (HAdd.hAdd.{0, 0, 0} va.toNat n)))
                          (Eq.{1}
                            (BitVec.extractLsb'
                              (HMul.hMul.{0, 0, 0} (8 : Nat)
                                (HSub.hSub.{0, 0, 0} q.toNat va.toNat))
                              (8 : Nat) v)
                            b)
                          (Eq.{1} (IsaWitness.Std.Translate.el0ReadByte? s q)
                            (Option.some.{0} b))) →
                have L :=
                  List.cons.{0} (Prod.mk.{0, 0} Bool.false (Prod.mk.{0, 0} va n))
                    (List.cons.{0} (Prod.mk.{0, 0} Bool.true (Prod.mk.{0, 0} va n)) List.nil.{0});
                IsaWitness.Std.Leak.MemFaultCutV3 s t L
                  (List.length.{0} (IsaWitness.Std.Leak.accBytes L))
                  (IsaWitness.Std.ByteLog.byteWrites va v n) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomic_write_done

theorem lastWrite_byteWrites :
    ∀ {m : Nat} (va : BitVec (64 : Nat)) (v : BitVec m) (q : BitVec (64 : Nat)) (k : Nat),
      LE.le.{0} (HAdd.hAdd.{0, 0, 0} va.toNat k) (HPow.hPow.{0, 0, 0} (2 : Nat) (64 : Nat)) →
        Eq.{1} (IsaWitness.Std.ByteLog.lastWrite (IsaWitness.Std.ByteLog.byteWrites va v k) q)
          (ite.{1}
            (And (LE.le.{0} va.toNat q.toNat) (LT.lt.{0} q.toNat (HAdd.hAdd.{0, 0, 0} va.toNat k)))
            (Option.some.{0}
              (BitVec.extractLsb'
                (HMul.hMul.{0, 0, 0} (8 : Nat) (HSub.hSub.{0, 0, 0} q.toNat va.toNat)) (8 : Nat)
                v))
            Option.none.{0}) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.lastWrite_byteWrites

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicSuccessDoneCut
