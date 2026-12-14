/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ErrorOrder
public import IsaWitness.Cycle.Proof.L6.L5C.LateReturns

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `ErrorOrderBridge` — connecting `ErrorOrder` and `ErrorQuiet` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Cycle.Proof.L6.L5C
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

end IsaWitness.Cycle.Proof.L6.L5C
