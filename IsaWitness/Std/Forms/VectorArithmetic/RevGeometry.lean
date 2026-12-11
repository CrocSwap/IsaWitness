/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.Geometry
public import IsaWitness.Std.Forms.VectorArithmetic.RevGeometry.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.RevGeometry.Defs

@[expose] public section

open Sail IsaWitness.Std.VectorLanes IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic

-- CORE: each REV container divides the vector into complete groups of legal elements.

namespace RevLayout

theorem bitsPos {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : 0 < g.bits := by
  cases g <;> simp [bits]

theorem groupPos {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : 0 < g.group := by
  cases g <;> simp [group]

theorem covers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) :
    g.lanes * g.bits = dataSize wide := by
  cases g <;> cases wide <;> decide

theorem insideGroup {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (container lane : Nat)
    (hc : container < g.containers) (hl : lane < g.group) :
    (container * g.group + lane + 1) * g.bits ≤ dataSize wide := by
  have ends : (container + 1) * g.group ≤ g.containers * g.group :=
    Nat.mul_le_mul_right _ hc
  have plus : (container + 1) * g.group = container * g.group + g.group :=
    Nat.succ_mul container g.group
  calc
    (container * g.group + lane + 1) * g.bits ≤ g.lanes * g.bits :=
      Nat.mul_le_mul_right _ (by unfold lanes; omega)
    _ = dataSize wide := g.covers

theorem scheduleCovers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (j : Nat)
    (hj : j < g.lanes) : ∃ p ∈ g.schedule, g.destination p = j := by
  let c := j / g.group
  let r := j % g.group
  let k := g.group - 1 - r
  have hc : c < g.containers := (Nat.div_lt_iff_lt_mul g.groupPos).mpr hj
  have hr : r < g.group := Nat.mod_lt _ g.groupPos
  have hk : k < g.group := by
    have := g.groupPos
    omega
  have ends : c * g.group + r = j := by
    simpa [c, r, Nat.mul_comm] using Nat.div_add_mod j g.group
  refine ⟨(c, k), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨c, List.mem_range'.mpr ⟨c, hc, by simp⟩, ?_⟩
    exact List.mem_map.mpr ⟨k, List.mem_range'.mpr ⟨k, hk, by simp⟩, rfl⟩
  · change c * g.group + (g.group - 1 - k) = j
    omega

theorem compute_overwrites {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand seed : BitVec (dataSize wide)) :
    g.schedule.foldl (g.put operand) seed = g.compute operand := by
  have normalized : g.put operand = fun result p =>
      Sail.BitVec.updateSubrange' result (g.destination p * g.bits) g.bits
        (element operand (g.source p) g.bits) := by
    funext result p
    exact insert_aligned _ _ _ g.bitsPos _
  simp only [compute, normalized]
  exact fold_seed_cover g.schedule g.destination (fun p => element operand (g.source p) g.bits)
    g.bitsPos g.covers g.scheduleCovers seed 0

end RevLayout
end IsaWitness.Std.Forms.VectorArithmetic
