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

theorem vset_frame {α : Type} {n : Nat} (v : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) (a :
    α)
    (h : i ≠ j) : (v.set i a hi).set j v[j] hj = v.set i a hi := by
  apply Vector.ext; intro k hk
  by_cases hkj : k = j
  · subst hkj; simp [Vector.getElem_set, h, Ne.symm h]
  · simp [Vector.getElem_set, hkj, Ne.symm hkj]

end IsaWitness.Std
