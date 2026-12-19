/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Scope

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Scoped single-run congruence plus scope preservation for `SailME`. -/
def WalkScopedE {ε α : Type} (scope : IsaWitness.Std.State → Prop) (m : SailME ε α) : Prop :=
  WalkCongrOn scope (ExceptT.run m) ∧ KeepsScope scope (ExceptT.run m)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
