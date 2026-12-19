/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderDefs

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureWriteBounds` — architectural target bounds (D1048) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem multipleFormat_bound {opc : BitVec 4} {size : BitVec 2} {q : BitVec 1}
    {shape : StructureShape} (h : multipleFormat opc size q = some shape) :
    shape.repeats + shape.registers ≤ 5 := by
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

private theorem rotate_lt3 (rt : Fin 32) {d : Nat} (hd : d < 3) :
    rotateRegister rt d ∈ [rt, rotateRegister rt 1, rotateRegister rt 2] := by
  have h0 : rotateRegister rt 0 = rt := by
    apply Fin.ext; simp [rotateRegister, Nat.mod_eq_of_lt rt.isLt]
  match d, hd with
  | 0, _ => simp [h0]
  | 1, _ => simp
  | 2, _ => simp

private theorem rotate_lt4 (rt : Fin 32) {d : Nat} (hd : d < 4) :
    rotateRegister rt d ∈
      [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3] := by
  have h0 : rotateRegister rt 0 = rt := by
    apply Fin.ext; simp [rotateRegister, Nat.mod_eq_of_lt rt.isLt]
  match d, hd with
  | 0, _ => simp [h0]
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp

theorem LaneFault.wordBound {w : BitVec 32} {a : UserRegs} {u : State}
    (h : LaneFault (structureTargets w) a u) :
    let rt := targetReg (w.extractLsb' 0 5)
    if w.getLsbD 24 then
      LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] a (projRegs u)
    else
      LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
        a (projRegs u) := by
  intro rt
  cases hb : w.getLsbD 24 with
  | true =>
    simp only [↓reduceIte]
    refine h.restrict fun pre i rest eq j hj => ?_
    unfold structureTargets at eq
    simp only [hb, ↓reduceIte] at eq
    let n := (if w.getLsbD 13 then 3 else 1) + (if w.getLsbD 21 then 1 else 0)
    change laneTargets n rt = pre ++ i :: rest at eq
    have hn : n ≤ 4 := by
      dsimp only [n]; split <;> split <;> omega
    have hlen : pre.length < n := by
      have := congrArg List.length eq
      simp only [laneTargets_length, List.length_append, List.length_cons] at this
      omega
    have htake : pre = (laneTargets n rt).take pre.length := by
      rw [eq]; simp
    have hmem : j ∈ laneTargets (n - 1) rt := by
      cases hn' : n with
      | zero => omega
      | succ m =>
        have hle : pre.length ≤ m := by omega
        rw [hn'] at htake
        have hj' : j ∈ (laneTargets (m + 1) rt).take pre.length := htake ▸ hj
        rw [laneTargets_take m pre.length rt hle] at hj'
        exact List.mem_of_mem_take hj'
    obtain ⟨d, hd, rfl⟩ := laneTargets_mem hmem
    exact rotate_lt3 rt (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine h.restrict fun pre i rest eq j hj => ?_
    unfold structureTargets at eq
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at eq
    cases hfmt : multipleFormat (w.extractLsb' 12 4) (w.extractLsb' 10 2) (w.extractLsb' 30 1) with
    | none => simp [hfmt] at eq
    | some shape =>
      simp only [hfmt] at eq
      have hmem : j ∈ multipleTargets (memorySize (w.extractLsb' 30 1) (w.extractLsb' 10 2))
          shape rt 0 shape.repeats := by
        rw [eq]; exact List.mem_append_left _ hj
      obtain ⟨r, hr, d, hd, rfl⟩ := multipleTargets_mem hmem
      have hsum := multipleFormat_bound hfmt
      exact rotate_lt4 rt (by omega)

end IsaWitness.Cycle.Proof.User.Lanes
