/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Census.EffectiveTCF
public import IsaWitness.Std.Arch.Readiness.Discharge

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- The evidence-backed VHE fixture supplies the census predicates and PAC
address-size premise even after the decode latch is updated. -/
theorem gb10_vhe_census_after_see (initial latch : Int) :
    CensusReady (Register.SEE.set latch (vheWitness initial).regs) ∧
      PacTxSZWellFormed (Register.SEE.set latch (vheWitness initial).regs) := by
  have census := gb10_discharges_census (vheWitnessMatches initial) (vheWitnessMairReady initial)
  have pac := vheHostPacTxSZ (vheWitnessShape initial) (vheWitnessTcrT1sz initial)
  exact ⟨census.setSEE latch, pacTxSZ_setSEE pac latch⟩

/-- A selector fixture with TCF0 set to the reserved encoding on a GB10
register state. This update supplies a concrete input for the fallback branch. -/
noncomputable def reservedTcfState : State :=
  let s := vheWitness (-1)
  let word := _update_SCTLR_EL2_Type_TCF0 (Register.SCTLR_EL2.get s.regs) 3#2
  { s with regs := Register.SCTLR_EL2.set word s.regs }

set_option maxRecDepth 12000 in
/-- The active host SCTLR bank supplies mode 3, but the asymmetric-mode feature
query is false, so the model reaches the bounded selector. -/
theorem gb10_reserved_tcf_witness :
    _get_SCTLR_EL2_Type_TCF0 (Register.SCTLR_EL2.get reservedTcfState.regs) = 3#2 ∧
      SimdAccess.hostAt reservedTcfState.regs = true ∧
      featureAt reservedTcfState.regs .FEAT_MTE4 = false ∧
      Runs (AArch64_EffectiveTCF EL0) reservedTcfState (fun _ _ => True) := by
  let s := vheWitness (-1)
  have matched := vheWitnessMatches (-1)
  have discharge := gb10_discharges_L1 matched (vheWitnessMairReady (-1))
  have ready : UserReady .«b_uncond_aarch64_instrs_branch_unconditional_immediate» s :=
    discharge.userReady _ rfl rfl (by decide) (by intro _ floor; cases floor)
  have host : SimdAccess.hostAt s.regs = true := vheHostAt (vheWitnessShape (-1))
  exact ⟨rfl, host, discharge.feature .FEAT_MTE4 false (by decide),
    Census.effectiveTCF_runs reservedTcfState EL0 rfl ready.noAArch32Above ready.securityEncoding⟩


end IsaWitness.Chip.GB10
