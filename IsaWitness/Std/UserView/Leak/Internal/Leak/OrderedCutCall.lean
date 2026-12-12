/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutStore

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

def plainAccsR : AccFnR
  | _, _, .mem m, v => memAccsR m v
  | _, _, _, _ => []

/-- Only ordinary stores. A successful writing atomic would fail the order
condition and needs a separate value function. -/
def plainWritesR : WriteFnR
  | _, _, .mem (.write va n _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, .mem (.writeP va n _ _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, .mem (.writePO va n _ _ _ w), _ => byteWrites va (w.cast (Nat.mul_comm n 8)) n
  | _, _, _, _ => []

variable {H : Handler} {A : AccFnR} {W : WriteFnR} {α : Type} {c : State → Call α}
  {k : α → Prog} {s f t g : State} {v : α}

theorem CutCoupled.call_ok (flat : H (c f) f = .ok v g)
    (real : (c s).run s = .ok v t)
    (cut : MemDoneCut s t (A f.regs (c f) v) (W f.regs (c f) v))
    (next : CutCoupled H A W (k v) t g) :
    CutCoupled H A W (.call c k) s f := by
  rw [CutCoupled]
  exact ⟨v, g, flat, .inl ⟨t, real, cut, next⟩⟩

theorem CutCoupled.call_abort {i wr} (flat : H (c f) f = .ok v g)
    (real : (c s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t (A f.regs (c f) v) i wr)
    (pre : wr <+: W f.regs (c f) v) :
    CutCoupled H A W (.call c k) s f := by
  rw [CutCoupled]
  exact ⟨v, g, flat, .inr ⟨t, i, wr, real, cut, pre⟩⟩

theorem CutCoupled.store_abort {va : BitVec 64} {n i : Nat} {a : AccessDescriptor}
    {w : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    (shape : op f = .mem (.write va n a w) ∨ (∃ p, op f = .mem (.writeP va n a p w)) ∨
      ∃ p hi, op f = .mem (.writePO va n a p hi w))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t [(true, va, n)] i (byteWrites va (w.cast (Nat.mul_comm n 8)) i))
    (le : i ≤ n) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  refine call_abort (i := i) (wr := byteWrites va (w.cast (Nat.mul_comm n 8)) i) flat real ?_ ?_
  · rcases shape with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> exact cut
  · rcases shape with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> exact byteWrites_prefix _ _ le

end
end IsaWitness.Std.Leak

