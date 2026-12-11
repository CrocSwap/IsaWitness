/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Debug.Internal.Config
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt

@[expose] public section

/-!
# GB10: the debug/profiling-off premise is inhabited

`Debug.Off ∧ Debug.UserCtx` holds at the evidence-backed VHE witness `vheWitness (-1)` (EDSCR.STATUS = 2, MDSCR_EL1 = 0,
OSECCR_EL1 = 0, SPE and BRBE disabled at EL0), so the OFF frames O1–O3 (`Debug.Off.profileOff`, `speHooks_off`,
`catchOff`) are not vacuous on GB10. The `Answers` fields use the configuration producers of `Std.Debug.Config`
(hw-1) and, for SPE, a drive of `StatisticalProfilingEnabled` under the witness's registers.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10
noncomputable section
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
drive_interface offSpe_native, offSpe_eq, offSpe_spec : fun (s : State) (hw : s.regs = (vheWitness (-1)).regs) =>
  StatisticalProfilingEnabled () s

theorem vheWitness_speOff : Debug.Answers (StatisticalProfilingEnabled ()) (vheWitness (-1)) false := by
  intro t ht
  obtain ⟨hr, hm, hg, he⟩ := ht
  unfold Exception.Drive.Keeps
  rw [offSpe_spec t hr]
  cases t
  simp only at hr hm hg he
  subst hr hm he
  refine ⟨?fin, ?hrun, ?r, ?m, ?g, ?e⟩
  case hrun => rfl
  all_goals rfl

theorem vheWitness_userCtx : Debug.UserCtx (vheWitness (-1)) :=
  Debug.UserCtx.of_ready ((gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«b_uncond_aarch64_instrs_branch_unconditional_immediate» rfl rfl (by decide) (by intro _ floor; cases floor))

theorem vheWitness_off : Debug.Off (vheWitness (-1)) where
  mdscr := ⟨rfl, rfl⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := Debug.edeccr_answers (vheWitness (-1))
      rwa [show BitVec.slice (Register.OSECCR_EL1.get (vheWitness (-1)).regs) 0 32 = 0#32 by decide +kernel] at h
    edecr := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel }
  speOff := vheWitness_speOff
  speIdle := by decide +kernel
  brbeOff := Debug.branchRecordAllowed_el0 _ vheWitness_userCtx.el0 (by decide +kernel) (by decide +kernel)
    (vheWitness_mdcrEl3_sbrbe _)

/-- The OFF premise is satisfiable on GB10, at a user-level AArch64 state. -/
theorem gb10_off_inhabited : ∃ s, Debug.Off s ∧ Debug.UserCtx s := ⟨_, vheWitness_off, vheWitness_userCtx⟩

end
end IsaWitness.Chip.GB10
