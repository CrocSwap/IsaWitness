module
public import IsaWitness.Cycle.S3.V2
public import IsaWitness.Chip.Readiness
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Std.Regime IsaWitness.Std.Debug
open IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

/-! D601 draft (cycle-design): the L2 statements generic over `ChipProfile`, as Props, for l4-fidelity's re-sign
package. Field/conclusion text is the signed L2 text (l2-gb10-cycle-statements, CycleL2Cfg) with `gb10` → `chip`,
`GB10ChipPart` → `CycleChipPart`, S3RunHyps/S3Conclusion → the S3 V2 thin hypotheses/conclusion. The instance
package proves each GB10 theorem as `<generic> gb10 (by decide) ...`. Draft, not signed. -/

namespace IsaWitness.Cycle.L2

/-- Every `UserReadyCycle` condition a chip profile closes (signed `GB10ChipPart`, no chip in it). -/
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

/-- The profile-data side conditions of the Full part: feature rows every core decides, and vector lengths
ready. Decidable; an instance closes it by `decide`. -/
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

/-- Census side conditions: every core decides the four census parameters, within the bounds the
model's well-formedness lemmas need (bounds as in CycleL2Cfg's `decide` steps; exact predicates fixed in the port). -/
structure CycleChipValid (chip : ChipProfile) : Prop extends CycleChipValidFull chip where
  noDebug89 : chip.commonFeature .FEAT_Debugv8p9 = some false
  paBits : ∀ i, ((chip.core i).microarchitecture.physicalAddressBits.map (fun n => decide (32 ≤ n ∧ n ≤ 52))) = some true
  debug : ∀ i, (chip.core i).microarchitecture.debugResources.isSome
  zeroBlock : ∀ i, (chip.core i).zeroBlockLogWords.isSome
  pmu : ∀ i, (chip.core i).microarchitecture.pmuEventCounterCounts.isSome

def chipPart_full_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValidFull chip → ∀ (s : State), MatchesChipFull chip s.regs →
    featureAt s.regs .FEAT_AA64EL0 = true ∧
    (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
      featureAt s.regs .FEAT_AA32EL3 = false) ∧
    ImplementationParametersWellFormed s.regs ∧ SecurityEncodingValid s.regs ∧
    BrbeRecordsWellFormed s.regs ∧ RmeDependencies s.regs ∧ Res0WalkWellFormed s.regs ∧
    GptConfigWellFormed s.regs ∧ RealmEL2 s.regs ∧ featureAt s.regs .FEAT_TME = false

def chipPart_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs → CycleChipPart s

def cfg_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs →
    KernelMaintainedCfg s.regs → ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Cfg s

def userReadyCycle_stmt : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip → ∀ (s : State), MatchesChipCensus chip s.regs →
    KernelMaintainedCfg s.regs → ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Register.SEE.get s.regs < 0 → UserReadyCycle s

/-- The S3 V2 hypotheses other than the chip-determined `ready` (`S3HypFullG` minus `ready`), as one Prop. -/
def S3RunHypsV2 (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  UserReadyCycle s → S3HypFullG canon inv s c acc

/-- `cycle_of`: S3 V2 (thin, canonical inventory `canon`, scope `S`) with `UserReadyCycle` replaced by the chip
profile's facts, `KernelMaintainedCfg`, `ModelTlbDisabled` and `ModelEmulatorOff`. -/
def cycle_stmt (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (chip : ChipProfile), CycleChipValid chip →
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor),
    MatchesChipCensus chip s.regs → KernelMaintainedCfg s.regs → ModelTlbDisabled s → ModelEmulatorOff s →
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → Register.SEE.get s.regs < 0 →
    S3RunHypsV2 canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc → S3RunScope real S inv s →
    S3ConclusionV2 real inv s c acc

end IsaWitness.Cycle.L2
