/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.ErrorCallsDefs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `BtiErrorCalls` — `ErrorCalls` for `.branchTargetException` (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Build `ErrorCalls` for `[.branchTargetException]` from a BTI call handler. -/
theorem btiErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hBti : ∀ {α : Type} (a : Call α) u, a.kind = .branchTargetException →
      ExecInvP W r u → Q u a →
      (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u)) ∧
      (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u))) :
    ErrorCalls @Q E W [.branchTargetException] r @term := by
  intro α a u hm hi hq
  rcases List.mem_singleton.1 hm with hk
  exact hBti a u hk hi hq

end IsaWitness.Cycle.Proof.User.Faults
