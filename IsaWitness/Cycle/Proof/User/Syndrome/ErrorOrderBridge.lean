/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Proof.User.Syndrome.LateReturns

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `ErrorOrderBridge` — connecting `ErrorOrder` and `ErrorQuiet` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Any `ErrorOrder` + `DrawsSafe` program is `ErrorQuiet` on the standard entry + user
locations (`ErrorOrder.quiet`). -/
theorem errorQuiet_of_errorOrder {p : Prog} (h : ErrorOrder p) (safe : p.DrawsSafe) :
    Prog.ErrorQuiet (IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
      @PartTakenTerm p :=
  ErrorOrder.quiet h safe

/-- Any `ErrorOrder` + `DrawsSafe` program is `ErrorQuiet` on any subset `R` of entry + user
locations. -/
theorem errorQuiet_of_errorOrder_sub {R : List Loc} {p : Prog}
    (hsub : ∀ r ∈ R, r ∈ IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
    (h : ErrorOrder p) (safe : p.DrawsSafe) :
    Prog.ErrorQuiet R @PartTakenTerm p :=
  prog_errorQuiet_mono hsub (ErrorOrder.quiet h safe)

end IsaWitness.Cycle.Proof.User.Syndrome
