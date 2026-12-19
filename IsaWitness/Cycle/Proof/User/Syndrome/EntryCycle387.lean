/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.FormExitConditions
public import IsaWitness.Cycle.Proof.User.TakenRegsFP
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryCycle357S
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `EntryCycle387` — `FormExitFP`, `ExactFormExit`, `EntryOffsetFP` -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Every `ExactFormExit` is a `FormExitFP` (`ExactFormExit.fp`). -/
theorem ExactFormExit.fp {p : Prog} {x r : State} (h : ExactFormExit p x r) :
    FormExitFP p x r := by
  intro u
  refine ⟨(h u).1, fun he nz => ?_⟩
  obtain ⟨hep, hpr⟩ := (h u).2 he nz
  exact ⟨hep, .inl hpr⟩

/-- Lift `RunOK2` from `FormErrorProjection` into `ExactFormExit`. -/
theorem exactFormExit_of_runOK2P {p : Prog} {x r : State}
    (h : RunOK2 (fun _ => True) (fun t => projRegs t = projRegs r)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs r)
      (p.run r)) :
    ExactFormExit p x r := by
  intro u
  refine ⟨?_, ?_⟩
  · intro e hrun hu _
    rw [hrun] at h
    have hnt : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hu ⊢
    simpa [RunOK2, hnt] using h.2
  · intro hrun nz
    rw [hrun] at h
    exact (by simpa [RunOK2, IsExceptionTaken] using h.2 : _ → _) nz

/-- Every `EntryOffset s t` implies `EntryOffsetFP s t`. -/
theorem entryOffsetFP_of_entryOffset {s t : State} (h : EntryOffset s t) :
    EntryOffsetFP s t := .inl h

end IsaWitness.Cycle.Proof.User.Syndrome
