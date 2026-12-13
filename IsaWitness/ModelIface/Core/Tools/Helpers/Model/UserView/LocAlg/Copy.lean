/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` (C4 split: copy_self/dst/src) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false

theorem vlow_merge_self {n : Nat} (m z : BitVec n) : (z &&& ~~~m) ||| (z &&& m) = z := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases z[j]
      <;> cases m[j] <;> rfl

theorem vlow_merge_dst {n : Nat} (m a b r : BitVec n) :
    (((r &&& ~~~m) ||| (b &&& m)) &&& ~~~m) ||| (a &&& m) = (r &&& ~~~m) ||| (a &&& m) := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases r[j] <;> cases m[j] <;> cases a[j] <;> cases b[j] <;> rfl

theorem vlow_merge_src {n : Nat} (m a b c : BitVec n) :
    (c &&& ~~~m) ||| (((b &&& ~~~m) ||| (a &&& m)) &&& m) = (c &&& ~~~m) ||| (a &&& m) := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases c[j] <;> cases m[j] <;> cases a[j] <;> cases b[j] <;> rfl

theorem regmap_set_self {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) : RegMap.set f k (f k)
    = f := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

theorem regmap_set_set {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (a b : α) :
    RegMap.set (RegMap.set f k a) k b = RegMap.set f k b := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

theorem regmap_set_get {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (a : α) :
    RegMap.set f k a k = a := by
  simp [RegMap.set]

set_option maxHeartbeats 4000000 in
/-- Copying a location from a register file into itself changes nothing. -/
theorem copy_self (l : Loc) (r : Regs) : l.copy r r = r := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, vlow_merge_self]; simp
  | _ => simp [Loc.copy, regmap_set_self]

set_option maxHeartbeats 4000000 in
/-- A second copy of the same location overrides the first. -/
theorem copy_dst (l : Loc) (a b r : Regs) : l.copy a (l.copy b r) = l.copy a r := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set,
                vlow_merge_dst]
  | _ => simp [Loc.copy, regmap_set_set]

set_option maxHeartbeats 4000000 in
/-- Copying `l` reads only `l` of the source. -/
theorem copy_src (l : Loc) (a b c : Regs) : l.copy (l.copy a b) c = l.copy a c := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, vlow_merge_src]
  | _ => simp [Loc.copy, regmap_set_get]

end IsaWitness.Std.UserView.LocAlg
