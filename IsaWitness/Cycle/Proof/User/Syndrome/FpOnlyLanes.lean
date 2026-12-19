/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.Base.Interface.Run

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `FpOnlyLanes` — generic `RangeTransfer` lane induction kit -/

open Sail ArmFull
open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Generic structural induction over `RangeTransfer.programFrom` for any `Prog` predicate `P`. -/
theorem rangeTransferFrom_property {α : Type} (P : Prog → Prop) (i n : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ j a k, (∀ v, P (k v)) → P (step j a k))
    (finish : ∀ a, P (next a)) :
    P (RangeTransfer.programFrom i n step accum next) := by
  induction n generalizing i accum with
  | zero => exact finish accum
  | succ n ih => exact each i accum _ fun v => ih (i + 1) v

/-- Generic structural induction over `RangeTransfer.program` for any `Prog` predicate `P`
(`FpOnlyLanes`). -/
theorem rangeTransfer_property {α : Type} (P : Prog → Prop) (n : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ j a k, (∀ v, P (k v)) → P (step j a k))
    (finish : ∀ a, P (next a)) :
    P (RangeTransfer.program n step accum next) :=
  rangeTransferFrom_property P 0 n step accum next each finish

end IsaWitness.Cycle.Proof.User.Syndrome
