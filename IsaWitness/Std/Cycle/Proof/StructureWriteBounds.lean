/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.MultipleErrorRegs
public import IsaWitness.Std.Forms.SimdStructure.Decode
import all IsaWitness.Std.Forms.SimdStructure.Decode
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem multipleFormat_bound {opc : BitVec 4} {size : BitVec 2} {q : BitVec 1} {shape : StructureShape}
    (h : multipleFormat opc size q = some shape) : shape.repeats + shape.registers ≤ 5 := by
  unfold multipleFormat at h
  cases eq : multipleShape opc with
  | none => simp [eq] at h
  | some s =>
    rw [eq, Option.bind_some] at h
    split at h
    · contradiction
    obtain rfl := Option.some.inj h
    unfold multipleShape at eq
    repeat' first | split at eq | contradiction | (cases eq; decide)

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
    obtain ⟨d,hd,eq⟩ := ih h
    refine ⟨d+1, by omega, ?_⟩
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
    · obtain ⟨l,hl,hj⟩ := List.mem_flatten.mp block
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
      obtain ⟨d,hd,eq⟩ := laneTargets_mem hj
      refine ⟨0, Nat.zero_lt_succ _, d, hd, ?_⟩
      rw [eq]
      apply Fin.ext
      simp only [rotateRegister]
      omega
    obtain ⟨r,hr,d,hd,eq⟩ := ih more
    exact ⟨r+1, by omega, d, hd, by rw [eq, show start + 1 + r = start + (r + 1) by omega]⟩

theorem LaneFault.restrict {targets : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault targets a u) {allowed : List (Fin 32)}
    (bound : ∀ pre i rest, targets = pre ++ i :: rest → ∀ j ∈ pre, j ∈ allowed) :
    LaneAgree allowed a (projRegs u) := by
  obtain ⟨pre,i,rest,eq,ha,_⟩ := h
  exact ⟨ha.1, fun j hj => ha.2 j fun hm => hj (bound pre i rest eq j hm)⟩

theorem LaneFault.singleBound {rt : Fin 32} {n : Nat} {a : UserRegs} {u : State}
    (h : LaneFault (laneTargets n rt) a u) (hn : n ≤ 4) :
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] a (projRegs u) := by
  apply h.restrict
  intro pre i rest eq j hj
  have hl (k : Nat) (r : Fin 32) : (laneTargets k r).length = k := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih => simp [laneTargets, ih]
  have len := congrArg List.length eq
  simp only [hl, List.length_append, List.length_cons] at len
  have first : j ∈ laneTargets pre.length rt := by
    have takeTargets (m k : Nat) (r : Fin 32) (hle : m ≤ k) :
        (laneTargets k r).take m = laneTargets m r := by
      induction m generalizing k r with
      | zero => simp [laneTargets]
      | succ m ih =>
        cases k with
        | zero => omega
        | succ k => rw [laneTargets, laneTargets, List.take_succ_cons, ih k _ (by omega)]
    rw [← takeTargets pre.length n rt (by omega), eq, List.take_left]
    exact hj
  obtain ⟨d,hd,rfl⟩ := laneTargets_mem first
  have hz : rotateRegister rt 0 = rt := by
    apply Fin.ext
    simp [rotateRegister, Nat.mod_eq_of_lt rt.isLt]
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [hz]

theorem LaneFault.multipleBound {sz : StructureSize} {shape : StructureShape} {rt : Fin 32}
    {a : UserRegs} {u : State} (h : LaneFault (multipleTargets sz shape rt 0 shape.repeats) a u)
    (bound : shape.repeats + shape.registers ≤ 5) :
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3] a (projRegs u) := by
  apply h.restrict
  intro pre i rest eq j hj
  have mem : j ∈ multipleTargets sz shape rt 0 shape.repeats := by
    rw [eq]
    exact List.mem_append_left _ hj
  obtain ⟨r,hr,d,hd,rfl⟩ := multipleTargets_mem mem
  have hz : rotateRegister rt 0 = rt := by
    apply Fin.ext
    simp [rotateRegister, Nat.mod_eq_of_lt rt.isLt]
  have : r+d = 0 ∨ r+d = 1 ∨ r+d = 2 ∨ r+d = 3 := by omega
  rcases this with e | e | e | e <;> simp [e, hz]

end
end IsaWitness.Std.Cycle.Proof
