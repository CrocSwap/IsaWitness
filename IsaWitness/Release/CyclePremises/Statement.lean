/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvcCycle
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
/-! # A state that meets the premises of the cycle theorem

The theorems about one cycle from EL0 ask for `S3HypFullG`, `CfgScope`, `WitnessedRetry` and `S3RunScope`. The
structure here puts all four together, with the full inventory. -/

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
set_option autoImplicit false
namespace IsaWitness.Release.Export.CyclePremises

/-- The four premises of the cycle theorem at `s`, with the full inventory and every lawful `real`. -/
structure Premises (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  hyp : S3HypFullG fullInventory fullInventory s c acc
  cfg : CfgScope s
  retry : WitnessedRetry fullInventory s c acc
  scope : ∀ (real : Type) [SailReal real] [SailReal.Laws real], S3RunScope real @LandScopeQ357S fullInventory s

end IsaWitness.Release.Export.CyclePremises
