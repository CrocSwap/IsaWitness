/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem

/-! # D369/A46: V3 conclusions of a coupled call step

A `CutCoupled` call step (as built by `CutCoupled.call_ok`, `TypedMem.coupleReadP`, `TypedMem.coupleStoreP`)
records a V2 memory cut for the actual call. Given the actual run and `NoSveData` over that run, the same step has
the V3 cut, and the continuation stays coupled:
- `CutCoupled.call_okV3`: ok run, giving `MemFaultCutV3` with full length
- `CutCoupled.call_abortV3`: an exception, giving `MemFaultCutV3` with a proper prefix and its write prefix
- `CutCoupled.readP_okV3`, `CutCoupled.read_okV3`, `CutCoupled.writePO_okV3`, `CutCoupled.writeP_okV3`: the
  read and store forms (`plainAccsR`/`plainWritesR`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {H : Handler} {A : AccFnR} {W : WriteFnR} {α : Type} {c : State → Call α}
  {k : α → Prog} {s f t : State} {v : α}

/-- **Ok step, V3**: an actual ok run with no SVE data event has the full V3 cut. -/
theorem CutCoupled.call_okV3 (hc : CutCoupled H A W (.call c k) s f) (real : (c s).run s = .ok v t)
    (ns : NoSveData s t) :
    ∃ g, H (c f) f = .ok v g ∧
      MemFaultCutV3 s t (A f.regs (c f) v) (accBytes (A f.regs (c f) v)).length (W f.regs (c f) v) ∧
      CutCoupled H A W (k v) t g := by
  rw [CutCoupled] at hc
  obtain ⟨v', g, flat, hc⟩ := hc
  rcases hc with ⟨t', real', cut, next⟩ | ⟨t', _, _, real', _, _⟩
  · rw [real] at real'
    cases real'
    exact ⟨g, flat, cut.toV3 ns, next⟩
  · rw [real] at real'; cases real'

/-- **Abort step, V3**: an actual exception with no SVE data event has a V3 proper-prefix cut. -/
theorem CutCoupled.call_abortV3 (hc : CutCoupled H A W (.call c k) s f)
    (real : (c s).run s = .error (.User (.Error_ExceptionTaken ())) t) (ns : NoSveData s t) :
    ∃ v g n wr, H (c f) f = .ok v g ∧
      MemFaultCutV3 s t (A f.regs (c f) v) n wr ∧ n < (accBytes (A f.regs (c f) v)).length ∧
      wr <+: W f.regs (c f) v := by
  rw [CutCoupled] at hc
  obtain ⟨v', g, flat, hc⟩ := hc
  rcases hc with ⟨t', real', _, _⟩ | ⟨t', n, wr, real', cut, pre⟩
  · rw [real] at real'; cases real'
  · rw [real] at real'
    cases real'
    obtain ⟨cutV3, lt⟩ := cut.toV3 ns
    exact ⟨v', g, n, wr, flat, cutV3, lt, pre⟩

variable {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}

/-- Pair-capable read (`readP`), V3. -/
theorem CutCoupled.readP_okV3 {pair : Bool} {op : State → Call (BitVec (n * 8))} {k : BitVec (n * 8) → Prog}
    {v : BitVec (n * 8)} (flatOp : op f = .mem (.readP va n acc pair))
    (hc : CutCoupled H plainAccsR W (.call op k) s f) (real : (op s).run s = .ok v t) (ns : NoSveData s t) :
    ∃ g, H (op f) f = .ok v g ∧ MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length
      (W f.regs (op f) v) ∧ CutCoupled H plainAccsR W (k v) t g := by
  obtain ⟨g, flat, cut, next⟩ := hc.call_okV3 real ns
  refine ⟨g, flat, ?_, next⟩
  rw [flatOp] at cut ⊢
  exact cut

/-- Plain read (`read`), V3. -/
theorem CutCoupled.read_okV3 {op : State → Call (BitVec (n * 8))} {k : BitVec (n * 8) → Prog}
    {v : BitVec (n * 8)} (flatOp : op f = .mem (.read va n acc))
    (hc : CutCoupled H plainAccsR W (.call op k) s f) (real : (op s).run s = .ok v t) (ns : NoSveData s t) :
    ∃ g, H (op f) f = .ok v g ∧ MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length
      (W f.regs (op f) v) ∧ CutCoupled H plainAccsR W (k v) t g := by
  obtain ⟨g, flat, cut, next⟩ := hc.call_okV3 real ns
  refine ⟨g, flat, ?_, next⟩
  rw [flatOp] at cut ⊢
  exact cut

/-- Ordered store (`writePO`), V3: the full byte writes of the payload. -/
theorem CutCoupled.writePO_okV3 {pair hi : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog} (flatOp : op f = .mem (.writePO va n acc pair hi w))
    (hc : CutCoupled H plainAccsR plainWritesR (.call op k) s f) (real : (op s).run s = .ok () t)
    (ns : NoSveData s t) :
    ∃ g, H (op f) f = .ok () g ∧ MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length
      (byteWrites va (w.cast (Nat.mul_comm n 8)) n) ∧ CutCoupled H plainAccsR plainWritesR (k ()) t g := by
  obtain ⟨g, flat, cut, next⟩ := hc.call_okV3 real ns
  rw [flatOp] at cut
  exact ⟨g, flat, cut, next⟩

/-- Pair-capable store (`writeP`), V3. -/
theorem CutCoupled.writeP_okV3 {pair : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog} (flatOp : op f = .mem (.writeP va n acc pair w))
    (hc : CutCoupled H plainAccsR plainWritesR (.call op k) s f) (real : (op s).run s = .ok () t)
    (ns : NoSveData s t) :
    ∃ g, H (op f) f = .ok () g ∧ MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length
      (byteWrites va (w.cast (Nat.mul_comm n 8)) n) ∧ CutCoupled H plainAccsR plainWritesR (k ()) t g := by
  obtain ⟨g, flat, cut, next⟩ := hc.call_okV3 real ns
  rw [flatOp] at cut
  exact ⟨g, flat, cut, next⟩

end

end IsaWitness.Std.Leak
