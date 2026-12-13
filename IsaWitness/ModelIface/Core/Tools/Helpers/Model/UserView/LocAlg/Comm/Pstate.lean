/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: PSTATE copies commute; public for the split)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_pstate_comm (f f₁ : PField)
    (h : overlap (.pstate f) (.pstate f₁) = false) (a b r : Regs) :
    (Loc.pstate f).copy a ((Loc.pstate f₁).copy b r) =
      (Loc.pstate f₁).copy b ((Loc.pstate f).copy a r) := by
  cases f <;> cases f₁ <;> first | rfl | (simp [overlap] at h)


end IsaWitness.Std.UserView.LocAlg
