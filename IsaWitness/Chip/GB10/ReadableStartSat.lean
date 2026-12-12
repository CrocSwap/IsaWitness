/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReadableLeafSat
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.ReadableLeafSat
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
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Chip.GB10.W11TdccL2Sat
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

private theorem readable_code : ∀ i : Fin 4, ReadableLeaf (Mapped.st false)
    ((Mapped.st false).regs._PC + BitVec.ofNat 64 i.val) := by
  refine four_leaves Mapped.pc0 Mapped.cfg_eq ?_
  rw [Mapped.memOf_st]
  decide +kernel

/-- The four readable instruction bytes, scoped configuration and a release
start with canonical inventory hold simultaneously on the mapped ADD state. -/
public theorem readable_start_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S fullInventory s c acc ∧ CfgScope s ∧
      (∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) := by
  have h : S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) :=
    { toS3HypBase := mapped_baseT, hdataBacked := Mapped.dataBacked }
  refine ⟨_, _, _, L1CycleStartPremises357S.ofS3Hyp h ?_, ?_, readable_code⟩
  · intro alt halt pa a g p hok
    rw [Mapped.wordOf halt hok]
    unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc
      NotDbgTempxtEnc NotGicTempxtEnc NotPmuTempxtEnc
    decide +kernel
  · unfold CfgScope
    decide +kernel

end IsaWitness.Chip.GB10.SplitStore

