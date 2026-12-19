/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.EsbCondition
public import IsaWitness.Cycle.Proof.S3V2.SystemScope
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model ArmFull
namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

/-- Existing S3V2 call-argument premises bundled for `[.sys, .userSys]` calls over an arbitrary
state `u` (no new premises). -/
def SysCallArgQ {α : Type} (u : State) (a : Call α) : Prop :=
  PartTakenQ u a ∧
  match a with
  | .sys op =>
      SysTagZeroScope op ∧
      (PartTakenTerm (Call.sys op) → (∀ f o, op ≠ .writePState f o) →
        LandScopeQImp u (.sys op) ∧ PmxevReadQ (.sys op))
  | .userSys op =>
      op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs
  | _ => True

end IsaWitness.Cycle.Proof.User.Structure
