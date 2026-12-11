/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Forms.Branch.GcsPlan
public import IsaWitness.Std.Forms.LoadStore.LS64.Ld64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv0

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Forms.LoadStore

set_option autoImplicit false

namespace IsaWitness.Chip.GB10

private theorem noLs64 {r : Regs} (profile : MatchesChipFull gb10 r) :
    featureAt r .FEAT_LS64 = false :=
  featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)

private theorem noLs64V {r : Regs} (profile : MatchesChipFull gb10 r) :
    featureAt r .FEAT_LS64_V = false :=
  featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)

private theorem noLs64AccData {r : Regs} (profile : MatchesChipFull gb10 r) :
    featureAt r .FEAT_LS64_ACCDATA = false :=
  featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)

theorem gb10_ld64b_decode_disabled (s : State) (profile : MatchesChipFull gb10 s.regs)
    (bti : Bool) (fields : Ld64b.Fields) :
    (Ld64b.D bti fields).run s = (EodCases.eodW bti Ld64b.undef).run s := by
  simp [Ld64b.D, Prog.run_test, noLs64 profile]

theorem gb10_st64b_decode_disabled (s : State) (profile : MatchesChipFull gb10 s.regs)
    (bti : Bool) (fields : St64b.Fields) :
    (St64b.D bti fields).run s = (EodCases.eodW bti St64b.undef).run s := by
  simp [St64b.D, Prog.run_test, noLs64 profile]

theorem gb10_st64bv_decode_disabled (s : State) (profile : MatchesChipFull gb10 s.regs)
    (bti : Bool) (fields : St64bv.Fields) :
    (St64bv.D bti fields).run s = (EodCases.eodW bti St64bv.undef).run s := by
  simp [St64bv.D, Prog.run_test, noLs64V profile]

theorem gb10_st64bv0_decode_disabled (s : State) (profile : MatchesChipFull gb10 s.regs)
    (bti : Bool) (fields : St64bv0.Fields) :
    (St64bv0.D bti fields).run s = (EodCases.eodW bti St64bv0.undef).run s := by
  simp [St64bv0.D, Prog.run_test, noLs64AccData profile]

/-- The same guard is used by the model before GCS call and return record accesses. -/
theorem gb10_gcs_record_guard_off (s : State) (profile : MatchesChipFull gb10 s.regs)
    (execution : ReadyBtiStep.ExecutionConfig s.regs) :
    gcsPushGuard s = .ok false s := by
  rw [gcsPushPlan s execution]
  simp [gcsPushSites, gcsPushAt, gcsSelected, gb10_no_gcs profile, BtiStep.bumpsState]

/-- RCW decode forms test THE before entering their memory bodies. -/
theorem gb10_rcw_feature_query_off (s : State) (profile : MatchesChipFull gb10 s.regs) :
    HaveTHExt () s = .ok false s := by
  rw [HaveTHExt, feature_run, gb10_no_the profile]

/-- The guard used by the memory model before choosing highest-address-first. -/
theorem gb10_highest_first_feature_query_off (s : State) (profile : MatchesChipFull gb10 s.regs) :
    HaveLRCPC3Ext () s = .ok false s := by
  have noLrcpc3 : featureAt s.regs .FEAT_LRCPC3 = false :=
    featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  rw [HaveLRCPC3Ext, feature_run, noLrcpc3]

theorem gb10_lse128_feature_query_off (s : State) (profile : MatchesChipFull gb10 s.regs) :
    HaveLSE128 () s = .ok false s := by
  have noLse128 : featureAt s.regs .FEAT_LSE128 = false :=
    featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  rw [HaveLSE128, feature_run, noLse128]

/-- Base MTE remains enabled even though the MTE2 feature is off. -/
theorem gb10_base_mte_feature_query_on (s : State) (profile : MatchesChipFull gb10 s.regs) :
    HaveMTEExt () s = .ok true s := by
  have mte : featureAt s.regs .FEAT_MTE = true :=
    featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  rw [HaveMTEExt, feature_run, mte]


end IsaWitness.Chip.GB10
