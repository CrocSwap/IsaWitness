/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Proof.User.Syndrome.ErrorQuietWrites

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `BTypeWriteProjection` — `BTypeCompatible` disjointness -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- `BTypeCompatible` is disjoint from every entry-read and user-projection location
(`BTypeWriteProjection.compatQuiet`). -/
theorem btypeCompat_disjoint_projection :
    ∀ r ∈ IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs,
      ∀ l ∈ ([Loc.field .BTypeCompatible] : Footprint),
      UserView.LocAlg.overlap r l = false := by
  unfold IsaWitness.Std.Exception.Iesb.entryReadLocs errorOrderUserLocs
  decide +kernel

/-- Writing `BTypeCompatible` preserves `Prog.ErrorQuiet` on the standard entry + user
locations. -/
theorem errorQuiet_markCompatible {Term : ∀ {α : Type}, Call α → Prop}
    {g : State → Regs → Regs} {p : Prog}
    (hp : Prog.ErrorQuiet (IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
      Term p) :
    Prog.ErrorQuiet (IsaWitness.Std.Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) Term
      (.setRegs g [.field .BTypeCompatible] p) :=
  prog_errorQuiet_setRegs_disj btypeCompat_disjoint_projection hp

end IsaWitness.Cycle.Proof.User.Syndrome
