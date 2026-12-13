/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

theorem vset_self {α : Type} {n : Nat} (v : Vector α n) (j : Nat) (hj : j < n) : v.set j v[j] hj = v
    := by
  apply Vector.ext; intro k hk
  by_cases hkj : k = j
  · subst hkj; simp [Vector.getElem_set]
  · simp [Vector.getElem_set, hkj, Ne.symm hkj]

theorem rset_self {κ α : Type} [DecidableEq κ] (m : RegMap κ α) (k : κ) : RegMap.set m k (m k) = m
    := by
  funext x
  by_cases hx : x = k
  · subst hx; simp [RegMap.set]
  · simp [RegMap.set, hx]

theorem bv_merge {w : Nat} (d m : BitVec w) : (d &&& ~~~m) ||| (d &&& m) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
      Bool.true_and]
  cases d.getLsbD k <;> cases m.getLsbD k <;> rfl

end IsaWitness.Std
