/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedAbortCut

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem prefix_silent_abortCutV3 {s u t : State} {w : Bool} {va : BitVec 64} {n k : Nat}
    {wr : List (BitVec 64 × BitVec 8)}
    (hk : k < n)
    (hpre : MemFaultCutV3 s u [(w, va, n)] k wr)
    (pTail : EventsPrefix u t)
    (qTail : dataVATraceV3 (eventDelta u t) = [])
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? u q = some b) :
    MemAbortCut s t [(w, va, n)] k wr ∧ MemFaultCutV3 s t [(w, va, n)] k wr := by
  have len := dataVATraceV3_length (eventDelta u t)
  rw [qTail, List.length_nil] at len
  have qTail2 :=
    List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta u t)).length = 0 by omega)
  have h3eq : dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta s u) := by
    rw [hpre.1.events.eventDelta_append pTail, dataVATraceV3_append, qTail, List.append_nil]
  have h2eq : dataVATraceV2 (eventDelta s t) = dataVATraceV2 (eventDelta s u) := by
    rw [hpre.1.events.eventDelta_append pTail, dataVATraceV2_append, qTail2, List.append_nil]
  have hlen : k < (accBytes [(w, va, n)]).length := by
    simp [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, hk]
  have hcut : MemFaultCut s t [(w, va, n)] k wr := by
    refine ⟨hpre.1.events.trans pTail, Nat.le_of_lt hlen, ?_, hpre.1.order, ?_⟩
    · intro b; simp only [runBytes, h2eq]; exact hpre.1.bytes b
    · intro q hq b hb; exact hpre.1.frame q hq b (hframe q hq b hb)
  refine ⟨⟨hcut, hlen⟩, ⟨hcut, ?_⟩⟩
  intro b; simp only [runBytesV3, h3eq]; exact hpre.2 b

theorem CutCoupled.pair_store_abortV3
    {H : Handler} {s f t g : State} {va : BitVec 64} {n k : Nat} {a : AccessDescriptor}
    {v : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    (shape : op f = .mem (.writeP va n a true v) ∨ op f = .mem (.writePO va n a true false v))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (hk : k < n)
    (cut : MemAbortCut s t [(true, va, n)] k (byteWrites va (v.cast (Nat.mul_comm n 8)) k)) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  refine CutCoupled.store_abort (a := a) (w := v) (i := k) ?_ flat real cut (Nat.le_of_lt hk)
  rcases shape with h | h
  · exact .inr (.inl ⟨true, h⟩)
  · exact .inr (.inr ⟨true, false, h⟩)

theorem CutCoupled.simd_store_abortV3
    {H : Handler} {s f t g : State} {va : BitVec 64} {k : Nat} {a : AccessDescriptor}
    {pair : Bool} {v : BitVec 128} {op : State → Call Unit} {cont : Unit → Prog}
    (flatOp : op f = .mem (.writePO va 16 a pair false v))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (hk : k < 16)
    (cut : MemAbortCut s t [(true, va, 16)] k (byteWrites va (v.cast (Nat.mul_comm 16 8)) k)) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f :=
  CutCoupled.store_abort (n := 16) (w := v) (i := k) (.inr (.inr ⟨pair, false, flatOp⟩))
    flat real cut (Nat.le_of_lt hk)

end IsaWitness.Std.Leak
