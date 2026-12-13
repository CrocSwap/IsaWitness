/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: field copies commute; public for the split) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false


theorem regmap_set_comm {κ α : Type} [DecidableEq κ] (f : RegMap κ α) {k k' : κ} (h : k ≠ k')
    (a b : α) :
    RegMap.set (RegMap.set f k a) k' b = RegMap.set (RegMap.set f k' b) k a := by
  funext x; simp only [RegMap.set]; split <;> split <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_field_comm (f f₁ : RField)
    (h : overlap (.field f) (.field f₁) = false) (a b r : Regs) :
    (Loc.field f).copy a ((Loc.field f₁).copy b r) =
      (Loc.field f₁).copy b ((Loc.field f).copy a r) := by
  cases f <;> cases f₁ <;> first | rfl | (simp [overlap] at h)


end IsaWitness.Std.UserView.LocAlg
