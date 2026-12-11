/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3HypDefs

/-!
# The L1 cycle-start premises, grouped by supplier (decision 186)

`L1CycleStartPremises inv s c acc` is the S3 hypothesis bundle `S3Hyp inv s c acc`, regrouped by WHO supplies each
field. It adds no premise and drops none: `Premises.Api` proves `l1CycleStartPremises_iff : … ↔ S3Hyp …`. Layers
above L1/L2 state their obligations against these four names instead of the about 30 fields.

* `ChipPremises s`: fixed by the implementation and by the firmware configuration below EL2 (`SCR_EL3`): features,
  implementation parameters, census atoms, the security state. L2 (`IsaWitness.Chip`) discharges them.
* `OsMaintainedPremises s`: configuration the software at EL1/EL2 sets and keeps at every EL0 cycle start
  (`KernelMaintainedCfg`, debug/catch/PMU off, entry and memory controls, data-memory backing, no software step).
* `WordPremises inv s c acc`: facts about the instruction word fetched at the PC and the inventory that covers it
  (classified, witnessed, inside the supported scope). They are supplied per program, by a PC-set invariant.
* `RunPremises s c acc`: the state of the run at a cycle start (EL0, AArch64, no pending SEE / transaction / reset /
  illegal state, the PC translation and its fetch access). The previous instruction or the exception return
  establishes them.

Field names and statements are copied from `S3HypBase` / `S3Hyp` / `UserReadyCycle` / `Cfg` without change.
Grouping notes:
* `memCfg` (`MemPremises`) combines chip features (LSE2, no MTE2) with an alignment control set at EL1. It is
  placed in `OsMaintainedPremises`, and its feature parts follow from the chip.
* `esbCfg` is quantified over the fetched word, so it is placed in `WordPremises`. Its state clause
  (`PSTATE.A = 0`, `VEsbActive = false`, `EDSCR.INTdis = 0`) is maintained by EL1/EL2 software.
* `ls64Out` and `invCanon` constrain the inventory the word is classified against, so they are in `WordPremises`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- Premises fixed by the implementation and the EL3 firmware configuration (L2 discharges them). -/
structure ChipPremises (s : State) : Prop where
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noAArch32Above :
    featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  nonSecure : UserView.NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  /-- decision 172/177: RES0 of `CPTR_EL3.ESM` without FEAT_SME and of `SCR_EL3.PIEn` without FEAT_S1PIE / S1POE
  (L2: `Gb10CptrEl3EsmRes0`, `Gb10ScrPienRes0`). -/
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false → _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1) ∧
      (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
        _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)

/-- Premises the EL1/EL2 software sets and maintains at every EL0 cycle start. -/
structure OsMaintainedPremises (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  memCfg : Mem.Store.MemPremises s
  pmuUserOff : PerfUserAccessOff s
  noStep : s.regs.PSTATE.SS = 0#1
  dataBacked : Cycle.DataMemoryBacked s

/-- Premises about the word fetched at the PC and the inventory that classifies it (supplied per program). -/
structure WordPremises (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → fullInventory f = some w

/-- The state of the run at a cycle start (established by the previous instruction or the exception return). -/
structure RunPremises (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get s.regs < 0
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = []
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

/-- **The L1 cycle-start premises** (decision 186): `S3Hyp`, grouped by supplier. -/
structure L1CycleStartPremises (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises inv s c acc
  runState : RunPremises s c acc

end

end IsaWitness.Std.Release
