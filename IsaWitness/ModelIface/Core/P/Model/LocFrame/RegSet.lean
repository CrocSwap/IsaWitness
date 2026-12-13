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

theorem rset_frame {κ α : Type} [DecidableEq κ] (m : RegMap κ α) (k k' : κ) (v : α) (h : k ≠ k') :
    RegMap.set (RegMap.set m k v) k' (m k') = RegMap.set m k v := by
  funext x
  by_cases hx : x = k'
  · subst hx; simp [RegMap.set, Ne.symm h]
  · simp [RegMap.set, hx]

end IsaWitness.Std
