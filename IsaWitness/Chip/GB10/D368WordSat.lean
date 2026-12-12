/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Word357Fetch
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3Word357Defs
import all IsaWitness.Std.Cycle.Proof.S3Word357FetchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms

/-!
# D368 controls: the structural word premise `WordFetch357S`

* Non-vacuity: the GB10 mapped start of `s3Hyp_cfgScope_sat` (W11CfgScopeSatT) also satisfies `WordFetch357S`, so
  `S3Hyp ∧ CfgScope ∧ WordFetch357S` is inhabited (kernel).
* Word controls (kernel): `MRS CNTVCT_EL0` (0xD53BE040) and `MRS PMXEVTYPER_EL0` (0xD53B9D20) satisfy `WordOK357S`;
  `MRS PMXEVCNTR_EL0` (0xD53B9D40, D357), `MSR PMXEVCNTR_EL0` (0xD51B9D40, D322), the GIC `MSR` 3 0 12 12 3
  (0xD518CC60, D335) and the debug `MSR` 2 0 0 0 5 (0xD51000A0, D332) do not.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.W11TdccL2Sat

namespace IsaWitness.Chip.GB10.D368WordSat
set_option autoImplicit false
set_option maxRecDepth 20000

public section

theorem cntvct_wordOK : WordOK357S 0xD53BE040#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem pmxevtyper_wordOK : WordOK357S 0xD53B9D20#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem pmxevcntr_mrs_not_wordOK : ¬ WordOK357S 0xD53B9D40#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem pmxevcntr_msr_not_wordOK : ¬ WordOK357S 0xD51B9D40#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem gic_msr_not_wordOK : ¬ WordOK357S 0xD518CC60#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem dbg_msr_not_wordOK : ¬ WordOK357S 0xD51000A0#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

/-- **Non-vacuity (D368)**: a full `S3Hyp` start with `CfgScope` and the structural word premise. -/
theorem s3Hyp_cfgScope_word357_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc ∧ CfgScope s ∧ WordFetch357S s c acc := by
  have hw : WordOK357S (W11TdccL2Sat.Mapped.wordAt false) := by
    unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
      NotDbgTempxtEnc NotGicTempxtEnc
    decide +kernel
  refine ⟨fullInventory, W11TdccL2Sat.Mapped.st false, W11TdccL2Sat.Mapped.wCfg false, W11TdccL2Sat.Mapped.wAcc false,
    { toS3HypBase := mapped_baseT, hdataBacked := W11TdccL2Sat.Mapped.dataBacked }, ?_, ?_⟩
  · unfold CfgScope
    decide +kernel
  · intro alt halt pa a g p hok
    rw [W11TdccL2Sat.Mapped.wordOf halt hok]
    exact hw

end

end IsaWitness.Chip.GB10.D368WordSat
