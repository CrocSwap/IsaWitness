/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesWriteV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem coupleStore_ok
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog}
    (shape : op f = .mem (.write va n acc w) ∨
      (∃ pair, op f = .mem (.writeP va n acc pair w)) ∨
      ∃ pair hi, op f = .mem (.writePO va n acc pair hi w))
    (cut : MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length
      (byteWrites va (w.cast (Nat.mul_comm n 8)) n))
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ next
  rcases shape with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> exact cut.1

theorem coupleWriteP
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog}
    (flatOp : op f = .mem (.writeP va n acc pair w))
    (cut : MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length
      (byteWrites va (w.cast (Nat.mul_comm n 8)) n))
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  coupleStore_ok (.inr (.inl ⟨pair, flatOp⟩)) cut real flat next

theorem coupleWritePO
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair hi : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog}
    (flatOp : op f = .mem (.writePO va n acc pair hi w))
    (cut : MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length
      (byteWrites va (w.cast (Nat.mul_comm n 8)) n))
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  coupleStore_ok (.inr (.inr ⟨pair, hi, flatOp⟩)) cut real flat next

theorem coupleStore_abort
    {H : Handler} {s t f g : State} {va : BitVec 64} {n i : Nat}
    {acc : AccessDescriptor} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog}
    (shape : op f = .mem (.write va n acc w) ∨
      (∃ pair, op f = .mem (.writeP va n acc pair w)) ∨
      ∃ pair hi, op f = .mem (.writePO va n acc pair hi w))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t [(true, va, n)] i (byteWrites va (w.cast (Nat.mul_comm n 8)) i))
    (le : i ≤ n) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  CutCoupled.store_abort shape flat real cut le

end TypedMem
end IsaWitness.Std.Leak
