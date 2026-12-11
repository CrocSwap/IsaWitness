/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Words
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Cycle.Proof.S7Inventory
public import IsaWitness.Std.Cycle.Proof.S3Slice
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
public import IsaWitness.Std.Cycle.DataMemory

/-!
# S3 (classified variant): the decomposition into named parts — STATEMENTS ONLY (draft for sign-off)

The cycle as the model runs it (proved: `cycleSplit`, `userStep`, `decodeExecuteA64`):

  `__TopLevel` = draws; catch[ TakePendingInterrupts; (not taken) RESET check; `__InstructionExecute` ] topHandler
  `__InstructionExecute` = userPrefix; catch[ userFetchAddr; `__FetchInstr`; userMid; `__DecodeExecute`;
                            PMU RETIRED ] execHandler; userEnd

Real-run states: `s` →draws→ `s0` →TPI(false)→ `s1` →RESET check→ `s2` →userPrefix→ `s3` →userFetchAddr→ `s4`
→fetch→ `sF` →userMid→ `sX` →program→ `sR` →PMU RETIRED→ `sP` →userEnd→ `t`.

Every part below is stated against the real-run segment equations from the cycle-start state `s` (no invented
intermediate relations), so each is independently provable and the implication only chains them.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Shared vocabulary -/

/-- The hypotheses of `s3_topLevel_cycle_classified`, bundled. -/
structure S3HypBase (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  ready : UserReadyCycle s
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  /-- AMENDMENT (signed by Doug): the PC translation has no UNPREDICTABLE residual choice. -/
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = []
  /-- AMENDMENT (signed by Doug; trust list: `ModelDefect.ldxpOverlap128`): no fetched word triggers the model defect. -/
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  /-- AMENDMENT (A) (signed by Doug, combined amendment): software step is off in PSTATE too (`FetchReady.noStep`; with `MDSCR_EL1.SS = 0` the
  bit is architecturally inert, but the fetch-side lemmas require it). -/
  noStep : s.regs.PSTATE.SS = 0#1
  /-- AMENDMENT (signed by Doug): no pending RESET (`Branchtypetaken ≠ RESET`); with it, modsys's halt path is out. -/
  hnoReset : BttNotReset s.regs
  /-- AMENDMENT (signed by Doug): not in an illegal-execution state (`PSTATE.IL = 0`); with `IL = 1` a hardware
  access-flag update would change memory before the illegal-state entry. -/
  hnoIllegal : s.regs.PSTATE.IL = 0#1
  /-- AMENDMENT (signed; proposed by modsys, holds on GB10 per launch-1): the synchronous-entry configuration
  (entry liveness, no TME, no NV2). -/
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  /-- AMENDMENT (proposed by l6-2; in under Doug's rule once launch-1 confirms GB10): the interrupt-entry
  configuration (entry liveness, no NMI, no TME, RAS), for `UserView.cyclePendingInterrupt_outcome`. -/
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  /-- AMENDMENT (signed by Doug, LS64 option (a)): on a chip implementing FEAT_LS64 the inventory omits the LS64
  forms (their accesses are outside L1's translation scope); without the feature they are witnessed and UNDEF. -/
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  /-- AMENDMENT (signed by Doug, same scope as S5): non-secure cycle (no RME, EL3 implemented, `SCR_EL3.NS = 1`); the
  fetch's exception branches step the software-step state machine at the entry level. Not derivable from `tr`:
  `CurrentSecurityState = NonSecure` also holds without EL3, and the model reads the effective, not the raw, NS bit. -/
  nonSecure : UserView.NonSecureCycle s.regs
  /-- AMENDMENT (signed by Doug 2026-12-10; scope limit): data-memory configuration at the cycle start
  (`FEAT_LSE2 = true`, `FEAT_MTE2 = false`, `AlignmentEnforced () = some false`, i.e. `Mem.Store.MemPremises s`). -/
  memCfg : Mem.Store.MemPremises s
  /-- AMENDMENT (signed by Doug 2026-12-10): RES0 of `SCR_EL3.GCSEn` without FEAT_GCS. The model's `GCSEnabled` never
  reads FEAT_GCS; below EL3 it is false only via `HaveEL EL3 ∧ SCR_EL3.GCSEn = 0`, so without this field GCSSS2 /
  GCSPOPM (`Call.sys .instrR`) would reach GCS memory at EL0. -/
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  /-- AMENDMENT (signed by Doug 2026-12-10, decision 14): the cycle's inventory is the generated one: every witness it
  holds is `fullInventory`'s witness for that form (it may omit forms, e.g. the LS64 forms under `ls64Out`). -/
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → fullInventory f = some w
  /-- AMENDMENT (signed by Doug 2026-12-10): Arm feature dependency LS64_V/LS64_ACCDATA ⇒ LS64. -/
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  /-- AMENDMENT (signed by Doug 2026-12-10): scope: no fetched word accesses the IMPLEMENTATION DEFINED system
  register / operation space (`op0 ∈ {01, 11}`, `CRn ∈ {1011, 1111}`; `ImpDefSysWord`). -/
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  /-- AMENDMENT (signed by Doug 2026-12-10): at an EL0 `ESB` (a fetched `ESB` word), SErrors are unmasked
  (`PSTATE.A = 0`), the `vESB` branch is inactive (`VEsbActive`), and external debug interrupts are enabled
  (`EDSCR.INTdis = 0b00`). -/
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  /-- AMENDMENT (signed batch 2, boss 2026-12-11 under D-BOSS-DECIDES): `FEAT_MTE_STORE_ONLY` is not implemented
  (option (a); GB10: chip `Data.lean`). Needed by the atomic call (`MemAtomic`'s store-only tag-check branch). -/
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  /-- AMENDMENT (signed batch 2, decision 45): EL0 access to the PMU is disabled, the Linux default (user access
  only via the `perf_user_access` sysctl, off by default): the schema's `PerfUserAccessOff`
  (`PMUSERENR_EL0` bits EN, CR, ER, UEN, IR clear; text aligned with burn-5's `PerfOffAt`). -/
  pmuUserOff : PerfUserAccessOff s
  /-- AMENDMENT (decision 133): excludes the configuration where the Arm model asserts (AddPAC/Auth with
  EffectiveMTX = 1 and no PAuth2): MTX with no enhanced PAC is unsupported by the model. EffectiveMTX = 1 needs
  FEAT_MTE4, and HaveEnhancedPAC2 is FEAT_PAuth2, so this field removes both asserts (sail 21805 and 21665). -/
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  /-- AMENDMENT (decision 172, Doug): RES0 of `CPTR_EL3.ESM` without FEAT_SME and of `SCR_EL3.PIEn` without
  FEAT_S1PIE / FEAT_S1POE. They are the last EL3 gates before an EL0 `MSR SVCR` / `MSR POR_EL0` write; the model's
  handlers never read the features, so without this field those writes would reach registers outside the S3 data
  locations (L2: `Gb10CptrEl3EsmRes0`, `Gb10ScrPienRes0`). -/
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false → _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1) ∧
      (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
        _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)

/-- **The S3 hypotheses**: `S3HypBase` and data-memory backing. -/
structure S3Hyp (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop
    extends S3HypBase inv s c acc where
  /-- AMENDMENT (signed by Doug, option 1): kernel-maintained data-memory backing. Without it an EL0 load of an
  unbacked physical byte ends in the model error `OutOfMemoryRange` (`S3DataMemCtl`). -/
  hdataBacked : Cycle.DataMemoryBacked s

/-! ## The parts -/

/-! ## Bundle and target -/

/-! ## The implication -/

end

end IsaWitness.Std.Cycle.Proof
