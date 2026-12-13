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

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: copy_comm, other locations part 1) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_gpr (i : Fin 31) (l' : Loc) (h : overlap (Loc.gpr i) l' = false) (a b r : Regs) :
    (Loc.gpr i).copy a (l'.copy b r) = l'.copy b ((Loc.gpr i).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_p (i : Fin 16) (l' : Loc) (h : overlap (Loc.p i) l' = false) (a b r : Regs) :
    (Loc.p i).copy a (l'.copy b r) = l'.copy b ((Loc.p i).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bVector_BitVec_32_4 (k : Bank_Vector_BitVec_32_4) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_32_4 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_32_4 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_32_4 k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bVector_BitVec_64_16 (k : Bank_Vector_BitVec_64_16) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_64_16 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_64_16 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_64_16 k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bBool (k : Bank_Bool) (l' : Loc) (h : overlap (Loc.bBool k) l' = false)
    (a b r : Regs) :
    (Loc.bBool k).copy a (l'.copy b r) = l'.copy b ((Loc.bBool k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bBitVec_56 (k : Bank_BitVec_56) (l' : Loc)
    (h : overlap (Loc.bBitVec_56 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_56 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_56 k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bBitVec_128 (k : Bank_BitVec_128) (l' : Loc)
    (h : overlap (Loc.bBitVec_128 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_128 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_128 k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bOption_InterruptID (k : Bank_Option_InterruptID) (l' : Loc)
    (h : overlap (Loc.bOption_InterruptID k) l' = false) (a b r : Regs) :
    (Loc.bOption_InterruptID k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bOption_InterruptID k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_bVector_BitVec_64_7 (k : Bank_Vector_BitVec_64_7) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_64_7 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_64_7 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_64_7 k).copy a r) := by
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
       | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
          first
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
          | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

end IsaWitness.Std.UserView.LocAlg
