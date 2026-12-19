/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.ProfileOrderDefs
public import IsaWitness.Cycle.Proof.User.Faults.BranchTail

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `ExclusiveFaultOrder` — exclusive load/store `ErrorOrder` (Row 303) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Exclusive load schema: `setExclusive` (non-terminal) -> `Mem.Call.read` (non-terminal) ->
`BranchTail` destination commit satisfies `ErrorOrder`. -/
theorem exclLoad_errorOrder {va : BitVec 64} {sz : Nat} {n : Nat} {acc : AccessDescriptor}
    {tail : BitVec (n * 8) → Prog} (htail : ∀ v, BranchTail (tail v)) :
    ErrorOrder (.call (fun _ => Call.mem (.setExclusive va sz)) fun _ =>
      .call (fun _ => Call.mem (.read va n acc)) tail) :=
  errorOrder_call_nonterm (fun _ h => h) fun _ =>
    errorOrder_call_nonterm (fun _ h => h) fun v => (htail v).errorOrder

/-- Exclusive store schema: `exclusivePass` (non-terminal) -> conditional `Mem.Call.write` ->
status register write (`BranchTail`) satisfies `ErrorOrder`. -/
theorem exclStore_errorOrder {va : BitVec 64} {sz : Nat} {n : Nat} {acc : AccessDescriptor}
    {val : BitVec (n * 8)} {okTail failTail : Prog}
    (hOk : BranchTail okTail) (hFail : BranchTail failTail) :
    ErrorOrder (.call (fun _ => Call.mem (.exclusivePass va sz)) fun passed =>
      .test (fun _ => passed)
        (.call (fun _ => Call.mem (.write va n acc val)) fun _ => okTail)
        failTail) :=
  errorOrder_call_nonterm (fun _ h => h) fun _ =>
    errorOrder_test (errorOrder_call_nonterm (fun _ h => h) fun _ => hOk.errorOrder)
      hFail.errorOrder

/-- Every `DrawsSafe` exclusive load/store `ErrorOrder` program also satisfies `ProfileOrder`. -/
theorem excl_profileOrder_of_errorOrder {p : Prog} (h : ErrorOrder p) (hsafe : p.DrawsSafe) :
    ProfileOrder p :=
  profileOrder_of_errorOrder h hsafe

end IsaWitness.Cycle.Proof.User.Faults
