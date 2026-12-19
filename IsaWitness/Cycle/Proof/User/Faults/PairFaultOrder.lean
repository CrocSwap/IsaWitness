/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.BranchTail

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `PairFaultOrder` — `ErrorOrder` for pair load/store schemas (Row 291) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Any pair load schema: descriptor + base address -> non-terminal pair `Mem.Call.readP` ->
register destination writes & writeback tail (`BranchTail`) satisfies `ErrorOrder`. -/
theorem pairLoad_errorOrder {n : Nat} {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool}
    {tail : BitVec (n * 8) → Prog} (htail : ∀ v, BranchTail (tail v)) :
    ErrorOrder (.call (fun _ => Call.mem (.readP va n acc pair)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) (fun v => (htail v).errorOrder)

/-- Any pair store schema: non-terminal `Mem.Call.writeP` -> writeback tail (`BranchTail`)
satisfies `ErrorOrder`. -/
theorem pairStore_errorOrder {n : Nat} {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} {tail : Unit → Prog} (htail : ∀ u, BranchTail (tail u)) :
    ErrorOrder (.call (fun _ => Call.mem (.writeP va n acc pair v)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) (fun u => (htail u).errorOrder)

/-- Ordered pair store schema (`Mem.Call.writePO`) followed by a `BranchTail` satisfies
`ErrorOrder`. -/
theorem pairStoreOrdered_errorOrder {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {pair hi : Bool} {v : BitVec (n * 8)} {tail : Unit → Prog}
    (htail : ∀ u, BranchTail (tail u)) :
    ErrorOrder (.call (fun _ => Call.mem (.writePO va n acc pair hi v)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) (fun u => (htail u).errorOrder)

/-- Two-phase pair transfer (first `readP` then second `readP` then `BranchTail`) satisfies
`ErrorOrder`. -/
theorem pairTwoRead_errorOrder {n : Nat} {va1 va2 : BitVec 64} {acc : AccessDescriptor}
    {pair : Bool} {tail : BitVec (n * 8) → BitVec (n * 8) → Prog}
    (htail : ∀ v1 v2, BranchTail (tail v1 v2)) :
    ErrorOrder (.call (fun _ => Call.mem (.readP va1 n acc pair)) fun v1 =>
      .call (fun _ => Call.mem (.readP va2 n acc pair)) fun v2 => tail v1 v2) :=
  errorOrder_call_nonterm (fun _ h => h) fun v1 =>
    pairLoad_errorOrder (fun v2 => htail v1 v2)

end IsaWitness.Cycle.Proof.User.Faults
