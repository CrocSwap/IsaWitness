/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.TakenRegsFP
public import IsaWitness.Cycle.Proof.L6.L5C.EntryCycle357S
public import IsaWitness.Cycle.Proof.L6.L5C.QueryProjection

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `EntryCycle387` — `FormExitFP`, `ExactFormExit`, `EntryOffsetFP` -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.L6

namespace IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

/-- Exact form exit: untaken undefined/unpredictable raises and taken exceptions both preserve
`projRegs` identically (`ExactFormExit`). -/
def ExactFormExit (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r)

/-- FP-status-permitting form exit: only a taken FP exception may advance FPSR cumulative flags
(`FormExitFP`, v10 `EntryCycle387`). -/
def FormExitFP (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ ProjEndFP r u)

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

end IsaWitness.Cycle.Proof.L6.L5C
