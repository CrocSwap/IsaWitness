/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.ExclusiveFaultOrder

@[expose] public noncomputable section

/-! # L5B (`M3`): `OrderedFamilies` — RCpc release/acquire load/store `ErrorOrder` (315) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Acquire / RCpc load schema (`Mem.Call.read` -> register commit + writeback `BranchTail`)
satisfies `ErrorOrder`. -/
theorem orderedLoad_errorOrder {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {tail : BitVec (n * 8) → Prog} (htail : ∀ v, BranchTail (tail v)) :
    ErrorOrder (.call (fun _ => Call.mem (.read va n acc)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) fun v => (htail v).errorOrder

/-- Release / RCpc store schema (`Mem.Call.write` -> writeback `BranchTail`) satisfies
`ErrorOrder`. -/
theorem orderedStore_errorOrder {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {val : BitVec (n * 8)} {tail : Unit → Prog} (htail : ∀ u, BranchTail (tail u)) :
    ErrorOrder (.call (fun _ => Call.mem (.write va n acc val)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) fun u => (htail u).errorOrder

/-- Acquire / release atomic RMW schema (`Mem.Call.atomic` -> destination commit `BranchTail`)
satisfies `ErrorOrder`. -/
theorem orderedAtomic_errorOrder {k : Nat} {va : BitVec 64} {cmp op : BitVec k}
    {acc : AccessDescriptor} {tail : BitVec k → Prog} (htail : ∀ v, BranchTail (tail v)) :
    ErrorOrder (.call (fun _ => Call.mem (.atomic va cmp op acc)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) fun v => (htail v).errorOrder

/-- Every `DrawsSafe` ordered load/store/atomic `ErrorOrder` program satisfies `ProfileOrder`. -/
theorem orderedFamily_profileOrder {p : Prog} (h : ErrorOrder p) (hsafe : p.DrawsSafe) :
    ProfileOrder p :=
  profileOrder_of_errorOrder h hsafe

end IsaWitness.Cycle.Proof.User.Faults
