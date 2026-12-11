/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem branchFixtureTakenEdge (f : Form) (sites : List Nat) :
    TakenBtiEdge
      (BtiStep.bumpsState sites {
        vheWitness (-1) with regs := Register.SEE.set f.seeIndex (vheWitness (-1)).regs }) := by
  apply (takenBtiEdge_iff _).2
  intro _ fault
  unfold btiFault at fault
  rw [BtiStep.bumpsState_regs] at fault
  have unguarded : Register.InGuardedPage.get
      (Register.SEE.set f.seeIndex (vheWitness (-1)).regs) = false := by rfl
  simp only [unguarded, Bool.false_and, Bool.false_eq_true] at fault

private theorem branchFixtureReady (f : Form) (upper : (-1 : Int) < f.seeIndex)
    (lower : f.seeFloor = none) : UserReady f (vheWitness (-1)) :=
  (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady f
    rfl rfl upper (by simp [lower])

private theorem branchFixtureGcsOff : featureAt (vheWitness (-1)).regs .FEAT_GCS = false :=
  gb10_no_gcs (vheWitnessMatches (-1)).full

open IsaWitness.Std.Forms.Branch

/-- The five decoder forms have a GB10 application that uses an actual unguarded user state.
The generic theorems also accept callers with a proved taken-BTI outcome. -/
theorem gb10_branch_noME {real : Type} [SailReal real] :
    (∀ x, NoME (__DecodeExecute (real := real) .__A64 (B.encode x)) (vheWitness (-1))) ∧
    (∀ x, NoME (__DecodeExecute (real := real) .__A64 (BL.encode x)) (vheWitness (-1))) ∧
    (∀ x, NoME (__DecodeExecute (real := real) .__A64 (BCond.encode x)) (vheWitness (-1))) ∧
    (∀ x, NoME (__DecodeExecute (real := real) .__A64 (CBZ.encode x)) (vheWitness (-1))) ∧
    (∀ x, NoME (__DecodeExecute (real := real) .__A64 (RET.encode x)) (vheWitness (-1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact b_noME x _ (branchFixtureReady B.form (by decide) rfl)
      vheWitness_off (branchFixtureTakenEdge B.form [])
  · intro x
    exact bl_noME x _ (branchFixtureReady BL.form (by decide) rfl)
      vheWitness_off branchFixtureGcsOff (branchFixtureTakenEdge BL.form [])
  · intro x
    exact bcond_noME x _ (branchFixtureReady BCond.form (by decide) rfl)
      vheWitness_off (branchFixtureTakenEdge BCond.form [])
  · intro x
    exact cbz_noME x _ (branchFixtureReady CBZ.form (by decide) rfl)
      vheWitness_off (branchFixtureTakenEdge CBZ.form [])
  · intro x
    exact ret_noME x _ (branchFixtureReady RET.form (by decide) rfl)
      vheWitness_off branchFixtureGcsOff (branchFixtureTakenEdge RET.form [4009])


end IsaWitness.Chip.GB10
end
