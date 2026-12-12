/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Chip.GB10.W11ScopeCard357
public import IsaWitness.Chip.GB10.D363CntvctSat
public import IsaWitness.Chip.GB10.AutiaFullV2Sat
public import IsaWitness.Chip.GB10.AddFullV2Sat
public import IsaWitness.Std.Cycle.Proof.S3ClassifiedFullV2

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.L1 IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- V2 evidence applies to the scoped statements only. The original card and its
older obligations retain their meanings. -/
public def landCycleEvidenceV2 : List Obligation := [
  ⟨"V2 taken bound under LandScopeQ357S with no dispatch residual",
    some ⟨_, @s3_partTaken_bound_finalV2⟩⟩,
  ⟨"V2 call census with decoded field ranges and the revised SIMD store condition",
    some ⟨_, @S3PartTakenCensusV2.census_enc_v2⟩⟩,
  ⟨"V2 draw safety for S3", some ⟨_, @S3PartTakenCensusV2.drawsSafe_s3_free⟩⟩,
  ⟨"V2 DC and IC translation and ZVA store frame", some ⟨_, @dcLeavesResV2_proved⟩⟩,
  ⟨"D367 scoped whole cycle with the no-target retry outcome and WitnessedRetry for generic inventories",
    some ⟨_, @s3ClassifiedScopedV2_proved⟩⟩,
  ⟨"D367 full inventory discharges WitnessedRetry under S3Hyp, CfgScope and S3RunScope",
    some ⟨_, @s3ClassifiedFullV2⟩⟩,
  ⟨"D363 generic CNTVCT_EL0 MRS is in scope", some ⟨_, @D363Sat.cntvct_callArgs⟩⟩,
  ⟨"D357 PMXEVCNTR_EL0 MRS is excluded for every Rt", some ⟨_, @D363Sat.pmxevcntr_outOfScope⟩⟩,
  ⟨"D367 mapped ADD reaches execution in scope", some ⟨_, @W11TdccL2Sat.add_fullV2_sat⟩⟩,
  ⟨"D367 mapped AUTIA requires the new retry outcome",
    some ⟨_, @W11TdccL2Sat.AutiaProbe.autia_fullV2_sat⟩⟩]

/-- All ten V2 rows carry evidence. Scope disclosures are separate. -/
public theorem landCycleEvidenceV2_checked :
    landCycleEvidenceV2.length = 10 ∧ landCycleEvidenceV2.all (fun r => r.evidence.isSome) = true :=
  ⟨rfl, rfl⟩

/-- Supplement the versioned card without changing the frozen release. -/
public def releaseL1CardLandV2 : Card :=
  { releaseL1Card357 with
    cycle := releaseL1Card357.cycle ++ [
      ⟨"SCOPE (D363) CfgScope at the actual initial state requires enSpmAtom, pmuSwAtom, " ++
        "FEAT_S1PIE and FEAT_S1POE absent, and tdccAtom. These are run conditions.", none⟩,
      ⟨"SCOPE (D322/D332/D335/D338/D357) LandScopeQ357S retains D167/D173/D195 and excludes " ++
        "implementation-defined MRS/MSR, PMU/debug/GIC writes excluded by SysRWScopeNoEnc and " ++
        "PMXEVCNTR_EL0 reads. The structural check covers executing retry forms too.", none⟩] ++
      landCycleEvidenceV2 }

end IsaWitness.Chip.GB10
