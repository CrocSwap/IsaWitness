/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedAbortPair

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem accBytes_take_prefix (w : Bool) (va : BitVec 64) {k n : Nat} (hle : k ≤ n) :
    (accBytes [(w, va, n)]).take k = accBytes [(w, va, k)] := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← List.map_take]
  congr 1
  apply List.ext_getElem
  · simp [hle]
  · intro i h1 h2
    simp

theorem cross_store_abortCutV3 {s u t : State} {va : BitVec 64} {n k : Nat}
    {v : BitVec (n * 8)}
    (hk : k < n)
    (hpre : MemFaultCutV3 s u [(true, va, k)] k (byteWrites va (v.cast (Nat.mul_comm n 8)) k))
    (pTail : EventsPrefix u t)
    (qTail : dataVATraceV3 (eventDelta u t) = [])
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? u q = some b) :
    MemAbortCut s t [(true, va, n)] k (byteWrites va (v.cast (Nat.mul_comm n 8)) k) ∧
    MemFaultCutV3 s t [(true, va, n)] k (byteWrites va (v.cast (Nat.mul_comm n 8)) k) := by
  have htake : (accBytes [(true, va, n)]).take k = accBytes [(true, va, k)] :=
    accBytes_take_prefix true va (Nat.le_of_lt hk)
  have hpre' : MemFaultCutV3 s u [(true, va, n)] k
      (byteWrites va (v.cast (Nat.mul_comm n 8)) k) := by
    have hle : k ≤ (accBytes [(true, va, n)]).length := by
      simp [accBytes, List.flatMap_cons, List.flatMap_nil, Nat.le_of_lt hk]
    refine ⟨⟨hpre.1.events, hle, ?_, ?_, hpre.1.frame⟩, ?_⟩
    · intro b
      have htk : (accBytes [(true, va, k)]).take k = accBytes [(true, va, k)] :=
        accBytes_take_prefix true va (Nat.le_refl k)
      rw [htake, ← htk]; exact hpre.1.bytes b
    · have htk : (accBytes [(true, va, k)]).take k = accBytes [(true, va, k)] :=
        accBytes_take_prefix true va (Nat.le_refl k)
      rw [htake, ← htk]; exact hpre.1.order
    · intro b
      have htk : (accBytes [(true, va, k)]).take k = accBytes [(true, va, k)] :=
        accBytes_take_prefix true va (Nat.le_refl k)
      rw [htake, ← htk]; exact hpre.2 b
  exact prefix_silent_abortCutV3 hk hpre' pTail qTail hframe

theorem CutCoupled.cross_store_abortV3
    {H : Handler} {s f t g : State} {va : BitVec 64} {n k : Nat} {a : AccessDescriptor}
    {v : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    (shape : op f = .mem (.write va n a v) ∨
      (∃ pair, op f = .mem (.writeP va n a pair v)) ∨
      ∃ pair hi, op f = .mem (.writePO va n a pair hi v))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (hk : k < n)
    (cut : MemAbortCut s t [(true, va, n)] k (byteWrites va (v.cast (Nat.mul_comm n 8)) k)) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f :=
  CutCoupled.store_abort (i := k) shape flat real cut (Nat.le_of_lt hk)

theorem CutCoupled.cross_load_abortV3
    {H : Handler} {Wf : WriteFnR} {s f t g : State} {va : BitVec 64} {n k : Nat}
    {a : AccessDescriptor} {v : BitVec (n * 8)}
    {op : State → Call (BitVec (n * 8))} {cont : BitVec (n * 8) → Prog}
    (shape : op f = .mem (.read va n a) ∨ ∃ pair, op f = .mem (.readP va n a pair))
    (flat : H (op f) f = .ok v g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t [(false, va, n)] k []) :
    CutCoupled H plainAccsR Wf (.call op cont) s f := by
  refine CutCoupled.call_abort (i := k) (wr := []) flat real ?_ List.nil_prefix
  rcases shape with h | ⟨_, h⟩ <;> rw [h] <;> exact cut

end IsaWitness.Std.Leak
