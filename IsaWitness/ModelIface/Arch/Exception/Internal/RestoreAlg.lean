/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 footprint: footprint-projection frames (`restore fp D`) give the receipt form `restore fp s t
  = s`. -/
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception
set_option autoImplicit false

theorem restore_cons (l : Loc) (fp : List Loc) (a r : ArmFull.Regs) :
    Footprint.restore (l :: fp) a r = Footprint.restore fp a (l.copy a r) := rfl

/-- Restoring the same (pairwise non-overlapping) footprint twice keeps only the second source. -/
theorem restore_restore (fp : List Loc) (hp : fp.Pairwise (fun l l' => overlap l l' = false))
    (a b r : ArmFull.Regs) : Footprint.restore fp a (Footprint.restore fp b r) = Footprint.restore
        fp a r := by
  induction fp generalizing r with
  | nil => rfl
  | cons l fp ih =>
    obtain ⟨hl, hp'⟩ := List.pairwise_cons.mp hp
    rw [restore_cons, restore_cons, restore_cons, copy_restore_comm hl, copy_dst, ih hp']

theorem restore_self (fp : List Loc) (a : ArmFull.Regs) : Footprint.restore fp a a = a := by
  induction fp with
  | nil => rfl
  | cons l fp ih => rw [restore_cons, copy_self, ih]

/-- A footprint projection that is unchanged (`restore fp D t = restore fp D s`) gives the receipt
  form. -/
theorem restore_of_proj (fp : List Loc) (hp : fp.Pairwise (fun l l' => overlap l l' = false))
    (D s t : ArmFull.Regs) (h : Footprint.restore fp D t = Footprint.restore fp D s) :
    Footprint.restore fp s t = s := by
  rw [← restore_restore fp hp s D t, h, restore_restore fp hp, restore_self]

end IsaWitness.Std.Exception
