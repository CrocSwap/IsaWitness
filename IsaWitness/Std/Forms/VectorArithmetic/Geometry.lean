/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorPermute.Layout
public import IsaWitness.Std.Forms.VectorArithmetic.Geometry.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.Geometry.Defs

@[expose] public section

open Sail IsaWitness.Std.VectorLanes IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic

-- CORE: legal scalar and vector arithmetic lane geometries and complete lane writes.

namespace Shape

theorem covers {w : Nat} (g : Shape w) : g.lanes * g.bits = w := by
  cases g
  · rfl
  · exact Layout.covers _

theorem positive {w : Nat} (g : Shape w) : 0 < g.bits := by
  cases g
  · decide
  · exact Layout.width_pos _

theorem legal {w : Nat} (g : Shape w) : IsaWitness.Std.SimdReg.Width w := by
  cases g
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact dataSize_legal _

theorem inBounds {w : Nat} (g : Shape w) (lane : Nat) (hl : lane < g.lanes) :
    (lane + 1) * g.bits ≤ w := by
  calc
    (lane + 1) * g.bits ≤ g.lanes * g.bits := Nat.mul_le_mul_right _ hl
    _ = w := g.covers

theorem pack_overwrites {w : Nat} (g : Shape w) (laneValue : Nat → BitVec g.bits) (seed : BitVec w) :
    (List.range' 0 g.lanes).foldl (fun result j => insert result j g.bits (laneValue j)) seed =
      g.packed laneValue := by
  simp only [packed, insert_aligned _ _ _ g.positive]
  exact fold_seed laneValue g.positive g.covers seed 0

end Shape

-- CORE: projecting a finite fold commutes with an update determined by the projection.
theorem fold_project {A B I : Type} (inputs : List I) (project : A → B)
    (step : A → I → A) (update : B → I → B)
    (agrees : ∀ a i, project (step a i) = update (project a) i) (init : A) :
    project (inputs.foldl step init) = inputs.foldl update (project init) := by
  induction inputs generalizing init with
  | nil => rfl
  | cons i rest ih => simp only [List.foldl_cons, ih (step init i), agrees]

end IsaWitness.Std.Forms.VectorArithmetic
