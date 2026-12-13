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

/-! # Location algebra: laws of `Loc.copy` (C4 split: copy_comm, other locations part 3) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem copy_comm_vlow (i : Fin 32) (l' : Loc) (h : overlap (Loc.vlow i) l' = false)
    (a b r : Regs) :
    (Loc.vlow i).copy a (l'.copy b r) = l'.copy b ((Loc.vlow i).copy a r) := by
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
theorem copy_comm_bVector_BitVec_32_16 (k : Bank_Vector_BitVec_32_16) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_32_16 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_32_16 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_32_16 k).copy a r) := by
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
theorem copy_comm_bBitVec_64 (k : Bank_BitVec_64) (l' : Loc)
    (h : overlap (Loc.bBitVec_64 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_64 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_64 k).copy a r) := by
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
theorem copy_comm_bVector_BitVec_32_31 (k : Bank_Vector_BitVec_32_31) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_32_31 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_32_31 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_32_31 k).copy a r) := by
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
theorem copy_comm_bBitVec_1 (k : Bank_BitVec_1) (l' : Loc)
    (h : overlap (Loc.bBitVec_1 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_1 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_1 k).copy a r) := by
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
theorem copy_comm_bBitVec_4 (k : Bank_BitVec_4) (l' : Loc)
    (h : overlap (Loc.bBitVec_4 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_4 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_4 k).copy a r) := by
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
theorem copy_comm_bVector_BitVec_64_64 (k : Bank_Vector_BitVec_64_64) (l' : Loc)
    (h : overlap (Loc.bVector_BitVec_64_64 k) l' = false) (a b r : Regs) :
    (Loc.bVector_BitVec_64_64 k).copy a (l'.copy b r) = l'.copy b
        ((Loc.bVector_BitVec_64_64 k).copy a r) := by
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
theorem copy_comm_bBitVec_2 (k : Bank_BitVec_2) (l' : Loc)
    (h : overlap (Loc.bBitVec_2 k) l' = false) (a b r : Regs) :
    (Loc.bBitVec_2 k).copy a (l'.copy b r) = l'.copy b ((Loc.bBitVec_2 k).copy a r) := by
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
