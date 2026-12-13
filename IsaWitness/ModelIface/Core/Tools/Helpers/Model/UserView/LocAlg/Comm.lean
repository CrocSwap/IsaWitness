/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Pstate

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: copy_comm) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Copies of non-overlapping locations commute. -/
theorem copy_comm (l l' : Loc) (h : overlap l l' = false) (a b r : Regs) :
    l.copy a (l'.copy b r) = l'.copy b (l.copy a r) := by
  cases l with
  | field f =>
    cases l' with
    | field f' => exact copy_field_comm _ _ h a b r
    | _ => cases f <;> rfl
  | pstate f =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => exact copy_pstate_comm _ _ h a b r
    | nzcv => cases f <;> rfl
    | _ => rfl
  | nzcv =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => cases f' <;> rfl
    | nzcv => simp [overlap] at h
    | _ => rfl
  | _ =>
    cases l' with
    | field f' => cases f' <;> rfl
    | _ =>
      first
      | rfl
      | (simp [overlap] at h
         simp only [Loc.copy, Fin.getElem_fin]
         congr 1
         first
         | exact regmap_set_comm _ h _ _
         | exact regmap_set_comm _ (Ne.symm h) _ _
         | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h,
              not_false_eq_true]
            first
            | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
            | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))


end IsaWitness.Std.UserView.LocAlg
