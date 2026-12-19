/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.RegisterProjectionDefs
public import IsaWitness.Cycle.Proof.S3V2.RunConditions

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Generic call obligation over `ExecInvP W r`, call predicate `Q`, and terminal classifier. -/
def ErrorCalls (Q : ∀ {α : Type}, State → Call α → Prop) (E : State → Prop)
    (W : Footprint) (ks : List CallKind) (r : State)
    (term : ∀ {α : Type}, Call α → Prop) : Prop :=
  ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → Q u a →
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u))

end IsaWitness.Cycle.Proof.User.Faults
