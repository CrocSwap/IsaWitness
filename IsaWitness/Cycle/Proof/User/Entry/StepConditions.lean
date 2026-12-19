/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Proof.S3V2.RunConditions
public import IsaWitness.Cycle.Proof.S3V2.TakenCondition

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.UserView Sail ArmFull
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Strong-to-strong step property (`Ps`, M12 StepHelpers). -/
def Ps (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- Weak-to-weak step property (`Pw`). -/
def Pw (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s → RunOK (ExecW sX) (ExcTakenDone W sX) (m s)

end IsaWitness.Std.Cycle.Proof
