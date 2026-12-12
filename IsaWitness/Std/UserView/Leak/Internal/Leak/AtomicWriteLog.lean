/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
public import IsaWitness.Std.Arch.Memory.Defs.Atomic
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.Mem.Store

/-- Record the computed operand of each writing atomic, preserving the
ordinary store log for the other calls. -/
def atomicWritesR : WriteFnR
  | _, _, .mem (@Mem.Call.atomic k va cmp op acc), old =>
    if atomicCmpFail acc.modop cmp old then []
    else byteWrites va (Atomic.result acc.modop old cmp op).2 (k / 8)
  | _, r, call, v => plainWritesR r call v

theorem atomic_log {n : Nat} (r : Regs) (va : BitVec 64) (acc : AccessDescriptor)
    (cmp op old : BitVec (8 * n)) :
    let c := Call.mem (Mem.Call.atomic va cmp op acc)
    let res := Atomic.result acc.modop old cmp op
    (plainAccsR r c old, atomicWritesR r c old) =
      if res.1 then ([(false, va, n)], [])
      else ([(false, va, n), (true, va, n)], byteWrites va res.2 n) := by
  have bridge : atomicCmpFail acc.modop cmp old = (Atomic.result acc.modop old cmp op).1 := by
    cases acc.modop <;> rfl
  simp only [plainAccsR, memAccsR, atomicWritesR, bridge, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  split <;> rfl

theorem cas_log {n : Nat} (r : Regs) (va : BitVec 64) (acc : AccessDescriptor)
    (cmp op old : BitVec (8 * n)) (cas : acc.modop = .MemAtomicOp_CAS) :
    let c := Call.mem (Mem.Call.atomic va cmp op acc)
    (plainAccsR r c old, atomicWritesR r c old) =
      if cmp = old then ([(false, va, n), (true, va, n)], byteWrites va op n)
      else ([(false, va, n)], []) := by
  dsimp only
  rw [atomic_log]
  by_cases h : cmp = old <;> simp [cas, Atomic.result, h]


end
end IsaWitness.Std.Leak

