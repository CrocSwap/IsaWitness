module
public import IsaWitness.Cycle.Interface.L2
public import IsaWitness.Cycle.Interface.RefConfigR1
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Std.Regime IsaWitness.Std.Debug
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

/-! D601/D604 draft (cycle-design): the L2 satisfiability and negative-control statements, generic
over `ChipProfile`, for l4-fidelity's L2 re-sign package. Signed source:
l2-gb10-cycle-statements (`gb10_cycle_satisfiable`, `gb10_cycle_satisfiable_mapped`,
`KeptCondition`, `keptConditions`, `KeptCondition.Holds`, `gb10_negativeControl`). Changes
against the signed text, each marked NEW or CHANGED below:
- `gb10` → a profile `chip` with witness choices `ch` and the decidable `SatValid chip ch` (NEW);
- `S3RunHypsBase`/`S3RunHyps` (V1) → `S3RunHypsV2` (S3 V2 fields without `ready`), plus
  `CfgScope`/`WitnessedRetry`;
- `S3Conclusion` → `S3ConclusionV2` at scope `S` (with `S3RunScope`). Draft, not signed. -/

namespace IsaWitness.Cycle.L2
@[expose] public section

/-- NEW (D601): the S3 V2 hypotheses other than `ready` (the chip-determined `UserReadyCycle`): the
fields of `S3HypFullG`, verbatim, without `ready`. Replaces the signed L2 `S3RunHyps` (which
mirrored V1). -/
structure S3RunHypsV2 (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc :
    AccessDescriptor) : Prop where
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
            (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  /-- AMENDMENT (signed by Doug): the PC translation has no UNPREDICTABLE residual choice. -/
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []
  /-- AMENDMENT (signed by Doug; trust list: `ModelDefect.ldxpOverlap128`): no fetched word triggers
the model defect. -/
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  /-- AMENDMENT (A) (signed by Doug, combined amendment): software step is off in PSTATE too
(`FetchReady.noStep`; with `MDSCR_EL1.SS = 0` the bit is architecturally inert, but the
fetch-side lemmas require it). -/
  noStep : s.regs.PSTATE.SS = 0#1
  /-- AMENDMENT (signed by Doug): no pending RESET (`Branchtypetaken ≠ RESET`); with it, modsys's
halt path is out. -/
  hnoReset : BttNotReset s.regs
  /-- AMENDMENT (signed by Doug): not in an illegal-execution state (`PSTATE.IL = 0`); with `IL = 1`
a hardware access-flag update would change memory before the illegal-state entry. -/
  hnoIllegal : s.regs.PSTATE.IL = 0#1
  /-- AMENDMENT (signed; proposed by modsys, holds on GB10 per launch-1): the synchronous-entry
configuration (entry liveness, no TME, no NV2). -/
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  /-- AMENDMENT (proposed by l6-2; in under Doug's rule once launch-1 confirms GB10): the
interrupt-entry configuration (entry liveness, no NMI, no TME, RAS), for
`UserView.cyclePendingInterrupt_outcome`. -/
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  /-- AMENDMENT (signed by Doug, LS64 option (a)): on a chip implementing FEAT_LS64 the inventory
omits the LS64 forms (their accesses are outside L1's translation scope); without the feature
they are witnessed
      and UNDEF. -/
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  /-- AMENDMENT (signed by Doug, same scope as S5): non-secure cycle (no RME, EL3 implemented,
`SCR_EL3.NS = 1`); the fetch's exception branches step the software-step state machine at the
entry level. Not derivable
      from `tr`: `CurrentSecurityState = NonSecure` also holds without EL3, and the model reads the
      effective, not the raw, NS bit. -/
  nonSecure : UserView.NonSecureCycle s.regs
  /-- AMENDMENT (signed by Doug 2026-12-10; scope limit): data-memory configuration at the cycle
start (`FEAT_LSE2 = true`, `FEAT_MTE2 = false`, `AlignmentEnforced () = some false`, i.e.
      `Mem.Store.MemPremises s`). -/
  memCfg : Mem.Store.MemPremises s
  /-- AMENDMENT (signed by Doug 2026-12-10): RES0 of `SCR_EL3.GCSEn` without FEAT_GCS. The model's
`GCSEnabled` never reads FEAT_GCS; below EL3 it is false only via `HaveEL EL3 ∧ SCR_EL3.GCSEn
= 0`, so without this
      field GCSSS2 / GCSPOPM (`Call.sys .instrR`) would reach GCS memory at EL0. -/
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  /-- AMENDMENT (signed by Doug 2026-12-10, decision 14): the cycle's inventory is the generated
one: every witness it holds is `fullInventory`'s witness for that form (it may omit forms,
e.g. the LS64 forms under
      `ls64Out`). -/
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w
  /-- AMENDMENT (signed by Doug 2026-12-10): Arm feature dependency LS64_V/LS64_ACCDATA ⇒ LS64. -/
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  /-- AMENDMENT (signed by Doug 2026-12-10): scope: no fetched word accesses the IMPLEMENTATION
DEFINED system register / operation space (`op0 ∈ {01, 11}`, `CRn ∈ {1011, 1111}`;
`ImpDefSysWord`). -/
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  /-- AMENDMENT (signed by Doug 2026-12-10): at an EL0 `ESB` (a fetched `ESB` word), SErrors are
unmasked (`PSTATE.A = 0`), the `vESB` branch is inactive (`VEsbActive`), and external debug
interrupts are
      enabled (`EDSCR.INTdis = 0b00`). -/
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  /-- AMENDMENT (signed batch 2, boss 2026-12-11 under D-BOSS-DECIDES): `FEAT_MTE_STORE_ONLY` is not
implemented (option (a); GB10: chip `Data.lean`). Needed by the atomic call (`MemAtomic`'s
store-only
      tag-check branch). -/
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  /-- AMENDMENT (signed batch 2, decision 45): EL0 access to the PMU is disabled, the Linux default
(user access only via the `perf_user_access` sysctl, off by default): the schema's
`PerfUserAccessOff` (`PMUSERENR_EL0` bits EN, CR, ER, UEN, IR clear; text aligned with
burn-5's `PerfOffAt`). -/
  pmuUserOff : PerfUserAccessOff s
  /-- AMENDMENT (decision 133): excludes the configuration where the Arm model asserts (AddPAC/Auth
with EffectiveMTX = 1 and no PAuth2): MTX with no enhanced PAC is unsupported by the model.
      EffectiveMTX = 1 needs FEAT_MTE4, and HaveEnhancedPAC2 is FEAT_PAuth2, so this field removes
      both asserts (sail 21805 and 21665). -/
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  /-- AMENDMENT (decision 172, Doug): RES0 of `CPTR_EL3.ESM` without FEAT_SME and of `SCR_EL3.PIEn`
without FEAT_S1PIE / FEAT_S1POE. They are the last EL3 gates before an EL0 `MSR SVCR` / `MSR
POR_EL0`
      write; the model's handlers never read the features, so without this field those writes would
      reach registers outside the S3 data locations (L2: `Gb10CptrEl3EsmRes0`, `Gb10ScrPienRes0`).
  -/
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false → _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) =
        0#1) ∧
      (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
        _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)
  hdataBacked : Cycle.DataMemoryBacked s

/-- CHANGED (signed `gb10_cycle`), FLAG FOR DOUG: a change of premise, not a rename. S3 V2 (thin,
canonical inventory `canon`, scope `S`) where the S3 premise `ready : UserReadyCycle s` is
REPLACED by the chip profile's facts (`MatchesChipCensus chip`, `CycleChipValid chip`),
`KernelMaintainedCfg`, `ModelTlbDisabled`, `ModelEmulatorOff`, EL0, AArch64 and SEE clean (as
the signed V1 `gb10_cycle` did); the other S3 V2 hypotheses are `S3RunHypsV2` plus `CfgScope`,
`WitnessedRetry`, `S3RunScope`. -/
def cycle_stmt (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip →
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor),
    MatchesChipCensus chip s.regs → KernelMaintainedCfg s.regs → ModelTlbDisabled s →
        ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Register.SEE.get s.regs < 0 →
    S3RunHypsV2 canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc → S3RunScope real S inv
        s →
    S3ConclusionV2 real inv s c acc

/-- NEW (D601): the chip-specific model-witness choices: the register bits the profile leaves open
(today `Chip.GB10.VheWitnessChoices`, plus the witness PE). The instance package gives them as
literals. -/
structure SatChoices where
  witnessPe : Nat
  pmuCounterCount : Nat
  tcrUnmeasured : BitVec 64
  sctlrUnmeasured : BitVec 64
  scrUnmeasured : BitVec 64
  inactiveControlWord : BitVec 64
  edscrWord : BitVec 32
  cptrWord : BitVec 64
  idUnmeasured : BitVec 64
  unmeasuredFeature : Bool

/-- CHANGED (D618; re-sign of `SatValid` only): decidable, data-only consistency of the choices with
the profile. New field `refR1`: the witness PE agrees with the reference configuration
`RefConfig.R1` on every feature (completed with `ch.unmeasuredFeature`), every ID row other than
MIDR/REVIDR, the microarchitecture census fields, the DCZID block size and the firmware SCR_EL3
bits. FLAG FOR DOUG: the generic sat/negctl theorems hold for any profile whose witness PE
matches R1; their generality covers ID values (MIDR/REVIDR), caches, memory map and the other
PEs. A chip that does not match R1 needs a new reference configuration (data plus re-sign). Also
CHANGED: field `pmu` compares `Option Bool` (explicit `decide`); as signed it compared `Option
Prop`, which is not decidable, so an instance could not close it by `decide` (C12). -/
structure SatValid (chip : ChipProfile) (ch : SatChoices) : Prop where
  valid : CycleChipValid chip
  pe : ch.witnessPe < chip.peCount
  pmu : ∀ h : ch.witnessPe < chip.peCount,
    ((chip.core ⟨ch.witnessPe, h⟩).microarchitecture.pmuEventCounterCounts.map
      (fun cs => decide (ch.pmuCounterCount ∈ cs))) = some true
  edscr : ch.edscrWord = 1#32 ∨ ch.edscrWord = 2#32
  refR1 : ∀ h : ch.witnessPe < chip.peCount,
    RefConfig.R1.Matches (chip.core ⟨ch.witnessPe, h⟩) ch.unmeasuredFeature ∧
    chip.firmware.scrEl3 = RefConfig.R1.scrEl3

/-- CHANGED (signed `gb10_cycle_satisfiable`, fault path): generic in `chip`/`ch`; V2 hypotheses,
now with `S3RunScope` at scope `S` (signed: `@LandScopeQ357S`). On the fault path no word is
fetched, so no form executes and `S3RunScope` holds vacuously. The joint, non-vacuous check is
the mapped form. -/
def cycle_satisfiable_stmt (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop) :
    Prop :=
  ∀ (chip : ChipProfile) (ch : SatChoices), SatValid chip ch →
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      MatchesChipCensus chip s.regs ∧ KernelMaintainedCfg s.regs ∧
      ModelTlbDisabled s ∧ ModelEmulatorOff s ∧
      s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ Register.SEE.get s.regs < 0 ∧
          s.regs.PSTATE.SS = 0#1 ∧
      CfgScope s ∧ ∀ inv : InventoryWitnesses, (∀ f w, inv f = some w → canon f = some w) →
        S3RunHypsV2 canon inv s c acc ∧
        ∀ (real : Type) [SailReal real] [SailReal.Laws real], S3RunScope real S inv s

/-- CHANGED (signed `gb10_cycle_satisfiable_mapped`): generic in `chip`/`ch`; V2 hypotheses. Covers
every premise of `cycle_stmt`, including `S3RunScope real S inv s` at the signed scope
`@LandScopeQ357S` (a real run, ADD (immediate), meets the scope at every call), so `cycle_stmt`
is not vacuous at that scope. -/
def cycle_satisfiable_mapped_stmt (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α →
    Prop) :
    Prop :=
  ∀ (chip : ChipProfile) (ch : SatChoices), SatValid chip ch →
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (inv : InventoryWitnesses),
      MatchesChipCensus chip s.regs ∧ KernelMaintainedCfg s.regs ∧
      ModelTlbDisabled s ∧ ModelEmulatorOff s ∧
      s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ Register.SEE.get s.regs < 0 ∧
          s.regs.PSTATE.SS = 0#1 ∧
      S3RunHypsV2 canon inv s c acc ∧ CfgScope s ∧ WitnessedRetry inv s c acc ∧
      (∀ (real : Type) [SailReal real] [SailReal.Laws real], S3RunScope real S inv s) ∧
      ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none

/-- One kept software condition or model assumption, as data for the controls. (signed, verbatim) -/
inductive KeptCondition where
  | atom (a : Atom)        -- one of the 17 `kernelMaintainedCfgAtoms`
  | edscrNonDebug
  | mair                   -- F1 (KMC field `mair`)
  | emulatorOff            -- F3 model assumption
  | tlbDisabled            -- model assumption

/-- The kept conditions: every KMC atom, EDSCR.STATUS ∈ {1,2}, MAIR, and the two model assumptions.
(signed, verbatim) -/
def keptConditions : List KeptCondition :=
  kernelMaintainedCfgAtoms.map .atom ++ [.edscrNonDebug, .mair, .emulatorOff, .tlbDisabled]

/-- `s` meets condition `k`. (signed, verbatim) -/
def KeptCondition.Holds (s : State) : KeptCondition → Prop
  | .atom a => a.holds s.regs = true
  | .edscrNonDebug =>
      (Atom.sys32 ._EDSCR 0 6 1#6).holds s.regs = true ∨ (Atom.sys32 ._EDSCR 0 6 2#6).holds s.regs =
          true
  | .mair => MairEncodingsWellFormed s.regs
  | .emulatorOff => ModelEmulatorOff s
  | .tlbDisabled => ModelTlbDisabled s

/-- CHANGED (signed `gb10_negativeControl`): generic in `chip`/`ch`; V2 hypotheses (without `ready`,
which contains the kept conditions) and V2 conclusion at scope `S`. -/
def negativeControl_stmt (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop) :
    Prop :=
  ∀ (chip : ChipProfile) (ch : SatChoices), SatValid chip ch →
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (k : KeptCondition), k ∈ keptConditions →
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (inv : InventoryWitnesses),
      MatchesChipCensus chip s.regs ∧
      (∀ k' ∈ keptConditions, k' ≠ k → k'.Holds s) ∧ ¬ k.Holds s ∧
      s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ Register.SEE.get s.regs < 0 ∧
          s.regs.PSTATE.SS = 0#1 ∧
      S3RunHypsV2 canon inv s c acc ∧ CfgScope s ∧ WitnessedRetry inv s c acc ∧ S3RunScope real S
          inv s ∧
      ¬ S3ConclusionV2 real inv s c acc

end
end IsaWitness.Cycle.L2
