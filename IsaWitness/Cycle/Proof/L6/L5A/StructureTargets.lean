/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs

@[expose] public section

/-! # L6 Lane L5A (`M3`): `StructureTargets` — SIMD structure destination schedules (D1048) -/

open IsaWitness.Std.LdstKit

namespace IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

/-- Target register index from a 5-bit encoding field. -/
def targetReg (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩

/-- Architectural next vector register modulo 32. -/
def nextVectorReg (rt : Fin 32) : Fin 32 :=
  ⟨(rt.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

/-- Rotate a vector register index forward by `delta` modulo 32. -/
def rotateRegister (first : Fin 32) (delta : Nat) : Fin 32 :=
  ⟨(first.val + delta) % 32, Nat.mod_lt _ (by decide)⟩

/-- Consecutive vector destinations with architectural wrap at register 32. -/
def laneTargets : Nat → Fin 32 → List (Fin 32)
  | 0, _ => []
  | n + 1, rt => rt :: laneTargets n (nextVectorReg rt)

/-- One group of consecutive registers per element, then restart at the
next register for each repeat of the structure shape. -/
def multipleTargets (sz : StructureSize) (shape : StructureShape) (rt : Fin 32)
    (start : Nat) : Nat → List (Fin 32)
  | 0 => []
  | n + 1 =>
    (List.replicate sz.elements (laneTargets shape.registers (rotateRegister rt start))).flatten ++
      multipleTargets sz shape rt (start + 1) n

theorem laneTargets_length : ∀ (n : Nat) (rt : Fin 32), (laneTargets n rt).length = n
  | 0, _ => rfl
  | n + 1, rt => by simp [laneTargets, laneTargets_length n]

theorem laneTargets_take : ∀ (n k : Nat) (rt : Fin 32), k ≤ n →
    (laneTargets (n + 1) rt).take k = (laneTargets n rt).take k
  | _, 0, _, _ => by simp
  | 0, _ + 1, _, h => by omega
  | n + 1, k + 1, rt, h => by
    have ih := laneTargets_take n k (nextVectorReg rt) (by omega)
    simp only [laneTargets, List.take_succ_cons] at ih ⊢
    rw [ih]

theorem laneTargets_mem {j rt : Fin 32} {n : Nat} (h : j ∈ laneTargets n rt) :
    ∃ d < n, j = rotateRegister rt d := by
  induction n generalizing rt with
  | zero => simp [laneTargets] at h
  | succ n ih =>
    rw [laneTargets] at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      apply Fin.ext
      simp [rotateRegister, Nat.mod_eq_of_lt (Fin.isLt _)]
    obtain ⟨d, hd, eq⟩ := ih h
    refine ⟨d + 1, by omega, ?_⟩
    rw [eq]
    apply Fin.ext
    simp only [nextVectorReg, rotateRegister]
    omega

theorem multipleTargets_mem {sz : StructureSize} {shape : StructureShape} {j rt : Fin 32}
    {start n : Nat} (h : j ∈ multipleTargets sz shape rt start n) :
    ∃ r < n, ∃ d < shape.registers, j = rotateRegister rt (start + r + d) := by
  induction n generalizing start with
  | zero => simp [multipleTargets] at h
  | succ n ih =>
    rw [multipleTargets] at h
    rcases List.mem_append.mp h with block | more
    · obtain ⟨l, hl, hj⟩ := List.mem_flatten.mp block
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
      obtain ⟨d, hd, eq⟩ := laneTargets_mem hj
      refine ⟨0, Nat.zero_lt_succ _, d, hd, ?_⟩
      rw [eq]
      apply Fin.ext
      simp only [rotateRegister]
      omega
    obtain ⟨r, hr, d, hd, eq⟩ := ih more
    exact ⟨r + 1, by omega, d, hd, by rw [eq, show start + 1 + r = start + (r + 1) by omega]⟩

end IsaWitness.Cycle.Proof.L6.L5A
