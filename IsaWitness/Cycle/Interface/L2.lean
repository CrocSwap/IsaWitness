module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Chip.Interface.Readiness
public import IsaWitness.Chip.Interface.Valid
public import IsaWitness.Chip.Interface.Discharge
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Std.Regime IsaWitness.Std.Debug
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-! D601 draft (cycle-design): the L2 statements generic over `ChipProfile`, as Props, for
l4-fidelity's re-sign package. Field/conclusion text is the signed L2 text
(l2-gb10-cycle-statements, CycleL2Cfg) with `gb10` → `chip`, `GB10ChipPart` → `CycleChipPart`,
S3RunHyps/S3Conclusion → the S3 V2 thin hypotheses/conclusion. The instance package proves each
GB10 theorem as `<generic> gb10 (by decide) ...`. Draft, not signed. -/

namespace IsaWitness.Cycle.L2
@[expose] public noncomputable section

/-- RENAMED (signed `GB10ChipPart`; fields verbatim): every `UserReadyCycle` condition a chip
profile closes. -/
structure CycleChipPart (s : State) : Prop where
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noAArch32Above :
    featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  debugResources : DebugResourcesWellFormed s.regs
  pmuCounters : PmuCountersWellFormed s.regs
  paMax : PAMaxWellFormed s.regs
  zeroBlock : ZeroBlockWellFormed s.regs
  brbeRecords : BrbeRecordsWellFormed s.regs
  rmeDependencies : RmeDependencies s.regs
  res0Walk : Res0WalkWellFormed s.regs
  gptConfig : GptConfigWellFormed s.regs
  realmEL2 : RealmEL2 s.regs
  noTme : featureAt s.regs .FEAT_TME = false

/-- NEW (D601): the profile-data side conditions of the Full part: feature rows every core decides,
and vector lengths ready. Decidable; an instance closes it by `decide`. -/
structure CycleChipValidFull (chip : ChipProfile) : Prop where
  aa64el0 : chip.commonFeature .FEAT_AA64EL0 = some true
  aa32el1 : chip.commonFeature .FEAT_AA32EL1 = some false
  aa32el2 : chip.commonFeature .FEAT_AA32EL2 = some false
  aa32el3 : chip.commonFeature .FEAT_AA32EL3 = some false
  noTme : chip.commonFeature .FEAT_TME = some false
  noRme : chip.commonFeature .FEAT_RME = some false
  noBrbe : chip.commonFeature .FEAT_BRBE = some false
  noD128 : chip.commonFeature .FEAT_D128 = some false
  noMte4 : chip.commonFeature .FEAT_MTE4 = some false
  vectorLengths : ∀ i, (chip.core i).vectorLengthsReady

/-- NEW (D601): census side conditions: every core decides the four census parameters, within the
bounds that the census well-formedness lemmas require (`CoreMatchesCensus.paMax`,
`.pmuWellFormed`, `.zeroBlockWellFormed`, `DebugResources.Matches.wellFormed`; debug count limit
16 without FEAT_Debugv8p9). FLAG FOR DOUG: the data bounds are the lemmas' preconditions, plus
two sufficient strengthenings: TAG_GRANULE always (not only under FEAT_MTE2), and at most 2
context-aware breakpoints. GB10 meets both. -/
structure CycleChipValid (chip : ChipProfile) : Prop extends CycleChipValidFull chip where
  noDebug89 : chip.commonFeature .FEAT_Debugv8p9 = some false
  paBits : ∀ i, ((chip.core i).microarchitecture.physicalAddressBits.map
    (fun w => decide ((w : Int) ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)))) = some true
  pmu : ∀ i, ((chip.core i).microarchitecture.pmuEventCounterCounts.map
    (fun cs => decide (∀ n ∈ cs, n ≤ 31))) = some true
  zeroBlock : ∀ i, ((chip.core i).zeroBlockLogWords.map
    (fun bs => decide (4 * 2 ^ bs.toNat ≤ MAX_ZERO_BLOCK_SIZE ∧ TAG_GRANULE ≤ 4 * 2 ^ bs.toNat))) =
        some true
  debug : ∀ i, ((chip.core i).microarchitecture.debugResources.map
    (fun d => decide (2 ≤ d.breakpoints ∧ d.breakpoints ≤ 16 ∧ 2 ≤ d.watchpoints ∧ d.watchpoints ≤
        16 ∧
      1 ≤ d.contextAwareBreakpoints ∧ d.contextAwareBreakpoints ≤ d.breakpoints ∧
      d.contextAwareBreakpoints ≤ 2))) = some true

/-- CHANGED (signed `gb10_chipPart_full`): `gb10` → `chip` with `CycleChipValidFull chip`. -/
def chipPart_full_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValidFull chip → ∀ (s : State), MatchesChipFull chip s.regs →
    featureAt s.regs .FEAT_AA64EL0 = true ∧
    (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
      featureAt s.regs .FEAT_AA32EL3 = false) ∧
    ImplementationParametersWellFormed s.regs ∧ SecurityEncodingValid s.regs ∧
    BrbeRecordsWellFormed s.regs ∧ RmeDependencies s.regs ∧ Res0WalkWellFormed s.regs ∧
    GptConfigWellFormed s.regs ∧ RealmEL2 s.regs ∧ featureAt s.regs .FEAT_TME = false

/-- CHANGED (signed `gb10_chipPart`): `gb10` → `chip` with `CycleChipValid chip`. -/
def chipPart_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs →
      CycleChipPart s

/-- CHANGED (signed `gb10_cfg`): `gb10` → `chip` with `CycleChipValid chip`. -/
def cfg_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs →
    KernelMaintainedCfg s.regs → ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Cfg s

/-- CHANGED (signed `gb10_userReadyCycle`): `gb10` → `chip` with `CycleChipValid chip`. -/
def userReadyCycle_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs →
    KernelMaintainedCfg s.regs → ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Register.SEE.get s.regs < 0 → UserReadyCycle
        s

end
end IsaWitness.Cycle.L2
