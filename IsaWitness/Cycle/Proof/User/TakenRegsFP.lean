/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserEntry

@[expose] public noncomputable section

/-! # User Lane L1: `TakenRegsFP` algebraic lemmas (D1040, v10 `Cycle.Proof.TakenRegsFP`) -/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

theorem fpsrSets_refl (a : BitVec 64) : FpsrSets a a :=
  ⟨0#64, by simp, by simp⟩

theorem fpsrSets_trans {a b c : BitVec 64} (h1 : FpsrSets a b) (h2 : FpsrSets b c) :
    FpsrSets a c := by
  obtain ⟨m1, k1, rfl⟩ := h1
  obtain ⟨m2, k2, rfl⟩ := h2
  refine ⟨m1 ||| m2, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, k1, k2, BitVec.or_zero]
  · rw [BitVec.or_assoc]

theorem projRegsFP_refl (x : UserRegs) : ProjRegsFP x x :=
  ⟨rfl, fpsrSets_refl _⟩

theorem projRegsFP_trans {x y z : UserRegs} (h1 : ProjRegsFP x y) (h2 : ProjRegsFP y z) :
    ProjRegsFP x z := by
  obtain ⟨e1, s1⟩ := h1
  obtain ⟨e2, s2⟩ := h2
  refine ⟨?_, fpsrSets_trans s1 s2⟩
  calc { z with fpStatus := x.fpStatus } = { y with fpStatus := x.fpStatus } := by rw [← e2]
    _ = x := e1

theorem projEndFP_congr {r r' u : State} (h : projRegs r = projRegs r') :
    ProjEndFP r u ↔ ProjEndFP r' u := by
  unfold ProjEndFP
  rw [h]

end IsaWitness.Cycle.Proof.User
