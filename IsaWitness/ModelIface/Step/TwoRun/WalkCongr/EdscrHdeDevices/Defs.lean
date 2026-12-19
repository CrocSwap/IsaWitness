/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeCore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Scope

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

structure EhScoped (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  indep : EdscrHdeIndepOn scope m
  keeps : KeepsScope scope m

def EhScopedE (scope : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  EhScoped scope (ExceptT.run m)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
