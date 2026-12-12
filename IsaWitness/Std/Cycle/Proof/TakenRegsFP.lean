/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Release.Premises.SvcSyncEndEsr
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
import all IsaWitness.Std.Cycle.Proof.FormErrorProjection

/-! # D387: the FP-trap projected end, lemmas

`TakenRegs` weakens to `TakenRegsFP`; both relations depend on the start only through `projRegs`; `ProjEndFP`
transfers across `SyncEnd` (same `projRegs`, same `entryEsr`); `ProjRegsFP` and `FpsrSets` are reflexive and
transitive. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem fpsrSets_refl (a : BitVec 64) : FpsrSets a a :=
  ⟨0#64, by simp, by simp⟩

theorem fpsrSets_trans {a b c : BitVec 64} (h1 : FpsrSets a b) (h2 : FpsrSets b c) : FpsrSets a c := by
  obtain ⟨m1, k1, rfl⟩ := h1
  obtain ⟨m2, k2, rfl⟩ := h2
  refine ⟨m1 ||| m2, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, k1, k2, BitVec.or_zero]
  · rw [BitVec.or_assoc]

theorem projRegsFP_refl (x : UserRegs) : ProjRegsFP x x :=
  ⟨rfl, fpsrSets_refl _⟩

theorem projRegsFP_trans {x y z : UserRegs} (h1 : ProjRegsFP x y) (h2 : ProjRegsFP y z) : ProjRegsFP x z := by
  obtain ⟨e1, s1⟩ := h1
  obtain ⟨e2, s2⟩ := h2
  refine ⟨?_, fpsrSets_trans s1 s2⟩
  calc { z with fpStatus := x.fpStatus } = { y with fpStatus := x.fpStatus } := by rw [← e2]
    _ = x := e1

theorem takenRegsFP_of_takenRegs {r u : State} (h : TakenRegs r u) : TakenRegsFP r u :=
  fun hel => ⟨(h hel).1, Or.inl (h hel).2⟩

theorem projEndFP_congr {r r' u : State} (h : projRegs r = projRegs r') : ProjEndFP r u ↔ ProjEndFP r' u := by
  unfold ProjEndFP
  rw [h]

theorem takenRegsFP_congr {r r' u : State} (h : projRegs r = projRegs r') :
    TakenRegsFP r u ↔ TakenRegsFP r' u := by
  unfold TakenRegsFP
  rw [projEndFP_congr h]

/-- **`ProjEndFP` across `SyncEnd`.** -/
theorem projEndFP_syncEnd {r u u' : State} (h : ProjEndFP r u) (sync : SyncEnd u u')
    (ready : CycleEpilogueReady u) (hel : u.regs.PSTATE.EL ≠ 0#2) : ProjEndFP r u' := by
  have hp : projRegs u' = projRegs u := Release.projRegs_of_syncEnd sync ready hel
  have he : Release.Boundary.entryEsr u' = Release.Boundary.entryEsr u := Release.syncEnd_keeps_entryEsr sync ready
  unfold ProjEndFP fpTrapExit at *
  rw [hp, he]
  exact h

end
end IsaWitness.Std.Cycle.Proof
