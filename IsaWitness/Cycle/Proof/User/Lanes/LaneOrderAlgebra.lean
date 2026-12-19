/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.LaneAgree

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LaneOrderAlgebra` — `LaneFault` and `LaneAgree` lemmas (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem LaneFault.empty_false {a : UserRegs} {u : State} : ¬ LaneFault [] a u := by
  rintro ⟨pre, i, rest, eq, _⟩
  cases pre <;> simp at eq

theorem LaneFault.epilogue_ready {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault ts a u) : CycleEpilogueReady u := by
  obtain ⟨_, _, _, _, _, ready, _⟩ := h
  exact ready

theorem LaneFault.mem_read_err {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (h : LaneFault ts a u) :
    ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧
      projRegs u = projRegs r := by
  obtain ⟨_, _, _, _, _, _, r, va, n, acc, herr, same⟩ := h
  exact ⟨r, va, n, acc, herr, same⟩

theorem LaneFault.cons_head {i : Fin 32} {ts : List (Fin 32)} {a : UserRegs} {u : State}
    (eq : projRegs u = a) (ready : CycleEpilogueReady u)
    (err : ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧
      projRegs u = projRegs r) :
    LaneFault (i :: ts) a u :=
  ⟨[], i, ts, rfl, LaneAgree.of_eq eq, ready, err⟩

theorem LaneFault.cons_tail {i : Fin 32} {ts : List (Fin 32)} {a b : UserRegs} {u : State}
    (step : LaneAgree [i] a b) (tail : LaneFault ts b u) :
    LaneFault (i :: ts) a u := by
  obtain ⟨pre, k, rest, eq, agree, ready, err⟩ := tail
  refine ⟨i :: pre, k, rest, by rw [eq]; rfl, ?_, ready, err⟩
  exact step.trans agree

theorem LaneFault.append_right {p q : List (Fin 32)} {a b : UserRegs} {u : State}
    (pref : LaneAgree p a b) (tail : LaneFault q b u) :
    LaneFault (p ++ q) a u := by
  obtain ⟨pre, k, rest, eq, agree, ready, err⟩ := tail
  refine ⟨p ++ pre, k, rest, by rw [eq, List.append_assoc], ?_, ready, err⟩
  exact pref.trans agree

theorem LaneAgree.vlow_outside_one {rt j : Fin 32} {a b : UserRegs}
    (h : LaneAgree [rt] a b) (hj : j ≠ rt) : a.vlow j = b.vlow j :=
  h.2 j (by simp [hj])

theorem LaneAgree.vlow_outside_two {r0 r1 j : Fin 32} {a b : UserRegs}
    (h : LaneAgree [r0, r1] a b) (h0 : j ≠ r0) (h1 : j ≠ r1) : a.vlow j = b.vlow j :=
  h.2 j (by simp [h0, h1])

theorem LaneAgree.vlow_outside_three {r0 r1 r2 j : Fin 32} {a b : UserRegs}
    (h : LaneAgree [r0, r1, r2] a b) (h0 : j ≠ r0) (h1 : j ≠ r1) (h2 : j ≠ r2) :
    a.vlow j = b.vlow j :=
  h.2 j (by simp [h0, h1, h2])

end IsaWitness.Cycle.Proof.User.Lanes
