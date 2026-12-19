/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.AlignCallKinds
public import IsaWitness.Cycle.Proof.User.Faults.ErrorCallsDefs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `AlignErrorCalls` — `ErrorCalls` for alignment faults (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Build `ErrorCalls` for `[.spAlignmentFault, .alignmentAbort]` from alignment handlers. -/
theorem alignErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hSp : ∀ {α : Type} (a : Call α) u, a.kind = .spAlignmentFault →
      ExecInvP W r u → Q u a →
      (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u)) ∧
      (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u)))
    (hAl : ∀ {α : Type} (a : Call α) u, a.kind = .alignmentAbort →
      ExecInvP W r u → Q u a →
      (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u)) ∧
      (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E
        ((a.run : SailM α) u))) :
    ErrorCalls @Q E W alignCallKinds r @term := by
  intro α a u hm hi hq
  simp only [alignCallKinds, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hk | hk
  · exact hSp a u hk hi hq
  · exact hAl a u hk hi hq

end IsaWitness.Cycle.Proof.User.Faults
