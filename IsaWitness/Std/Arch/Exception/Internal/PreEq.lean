/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.Pre

@[expose] public section

/-! `seg2` without the synchronous-error barrier is `pre2` followed by `catchEoi`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : SailM α) (f : α → SailM β) :
    ((if c then a else b) >>= f) = (if c then a >>= f else b >>= f) := by
  by_cases h : c <;> simp [h]

theorem seg2_pre (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (from_32 : Bool) :
    seg2 el rec ret off false from_32 = (pre2 el rec ret off false from_32 >>= fun _ => catchEoi) := by
  simp only [seg2, pre2, catchEoi, bind_assoc, Bool.false_eq_true, if_false, pure_bind, ite_bind_eq]

end IsaWitness.Std.Exception
