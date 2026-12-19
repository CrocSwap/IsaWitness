/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

def FpOnly {α : Type} (m : Effects α) : Prop :=
  match m with
  | .pure _ => True
  | .alternate k | .query _ k => ∀ b, FpOnly (k b)
  | .ufc k | .tinyRound _ k | .bump _ k | .fpException _ _ k => FpOnly k
  | .choose _ _ _ _ k => ∀ v, FpOnly (k v)
  | .raise _ => False

def EarlyOnly {ρ α : Type} (m : Early ρ α) : Prop := FpOnly m.run

end IsaWitness.Release.Export.UserAccess
