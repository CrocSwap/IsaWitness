/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.PairFaultOrder

@[expose] public noncomputable section

/-! # L5B (`M3`): `SingleFaultOrder` — `ErrorOrder` on reg-offset loads/stores (Row 302) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Single register-offset load: peek base/offset -> non-terminal `Mem.Call.read` ->
destination write + writeback (`BranchTail`) satisfies `ErrorOrder`. -/
theorem singleLoad_errorOrder {α : Type} {f : Regs → α}
    {va : α → BitVec 64} {n : Nat} {acc : α → AccessDescriptor}
    {tail : α → BitVec (n * 8) → Prog} (htail : ∀ a v, BranchTail (tail a v)) :
    ErrorOrder (.peek f fun a => .call (fun _ => Call.mem (.read (va a) n (acc a))) (tail a)) :=
  errorOrder_peek fun a => errorOrder_call_nonterm (fun _ h => h) fun v => (htail a v).errorOrder

/-- Single register-offset store: peek base/offset/value -> non-terminal `Mem.Call.write` ->
writeback (`BranchTail`) satisfies `ErrorOrder`. -/
theorem singleStore_errorOrder {α : Type} {f : Regs → α}
    {va : α → BitVec 64} {n : Nat} {acc : α → AccessDescriptor}
    {val : α → BitVec (n * 8)} {tail : α → Unit → Prog} (htail : ∀ a u, BranchTail (tail a u)) :
    ErrorOrder (.peek f fun a =>
      .call (fun _ => Call.mem (.write (va a) n (acc a) (val a))) (tail a)) :=
  errorOrder_peek fun a => errorOrder_call_nonterm (fun _ h => h) fun u => (htail a u).errorOrder

/-- Bump-prefixed single load/store schema satisfies `ErrorOrder`. -/
theorem singleBumps_errorOrder (sites : List Nat) {k : Prog} (hk : ErrorOrder k) :
    ErrorOrder (BtiStep.bumps sites k) := by
  induction sites with
  | nil => exact hk
  | cons s rest ih => exact ih

end IsaWitness.Cycle.Proof.User.Faults
