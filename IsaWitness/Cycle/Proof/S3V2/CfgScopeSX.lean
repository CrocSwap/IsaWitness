/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Arch.Interface.S3ReachCfg

/-!
# S3 V2 `cfgScope_sX` (D899)

Discharges `S3V2Top.Facts.cfgScope_sX` from `ModelIface.Arch.S3ReachCfg.Facts` with zero
`ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.CfgScopeSX
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

/-- D899: discharges `S3V2Top.Facts.cfgScope_sX`. -/
theorem cfgScope_sX_proved [hRC : IsaWitness.ModelIface.Arch.S3ReachCfg.Facts]
    {canon : InventoryWitnesses} : S3V2F.cfgScope_sX canon := by
  intro inv s c acc H sF sX drawn w hReach hFeat ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨em, ep⟩ := hRC.reachExec_mdscr_pmu H.ready.cfg.cycleReady.edesrZero H.hnoReset hReach
  refine ⟨?_, ?_, (hFeat _).trans h3, (hFeat _).trans h4, ?_⟩
  · simp only [enSpmAtom, Atom.holds] at h1 ⊢; rw [em]; exact h1
  · simp only [pmuSwAtom, Atom.holds] at h2 ⊢; rw [ep]; exact h2
  · simp only [tdccAtom, Atom.holds] at h5 ⊢; rw [em]; exact h5

end IsaWitness.Cycle.Proof.S3V2.CfgScopeSX
