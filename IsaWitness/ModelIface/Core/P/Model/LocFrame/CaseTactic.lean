/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.VectorMask
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.RegSet

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- The per-case tactic of `Loc.copy_frame`, after both locations are split. -/
macro "frame_case" : tactic => `(tactic| first
    | rfl
    | (simp [Loc.overlaps] at *; done)
    | (simp [Loc.copy, vset_self, rset_self, bv_merge]; done)
    | (revert ‹Loc.overlaps _ _ = false›
       rename_i i j
       intro hh
       have hne : i.val ≠ j.val := by
         intro e; simp [Loc.overlaps, Fin.ext e] at hh
       simp only [Loc.copy]
       congr 1
       first
       | exact vset_frame _ _ _ _ _ _ hne
       | exact zv_frame _ _ _ _ _ _ _ hne)
    | (revert ‹Loc.overlaps _ _ = false›
       rename_i k k'
       intro hh
       have hne : k ≠ k' := by
         intro e; subst e; simp [Loc.overlaps] at hh
       simp only [Loc.copy]
       congr 1
       exact rset_frame _ _ _ _ hne)
    | (revert ‹Loc.overlaps _ _ = false›
       rename_i g
       cases g <;> intro <;> first | rfl | (simp [Loc.overlaps] at *; done)))

end IsaWitness.Std
