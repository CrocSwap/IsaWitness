module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.TranslateFeatures` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Memory.Internal.TranslateFeatures`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Mem
open ArmFull IsaWitness.Std

/-- Each feature `AArch64_TranslateAddress` reads, with its GB10 value. -/
def translateFeatures : List (Feature × Bool) := [
    (.FEAT_AA32EL0, false), (.FEAT_AA32EL1, false), (.FEAT_AA32EL2, false), (.FEAT_AA32EL3, false),
    (.FEAT_AA64EL0, true), (.FEAT_AA64EL1, true), (.FEAT_AA64EL2, true), (.FEAT_AA64EL3, true),
        (.FEAT_ABLE, false),
    (.FEAT_AIE, false), (.FEAT_BBM, true), (.FEAT_BRBE, false), (.FEAT_BRBEv1p1, false), (.FEAT_BTI,
        true),
    (.FEAT_CMOW, false), (.FEAT_D128, false), (.FEAT_DIT, true), (.FEAT_Debugv8p2, true),
        (.FEAT_Debugv8p4, true),
    (.FEAT_Debugv8p9, false), (.FEAT_DoubleLock, false), (.FEAT_E0PD, true), (.FEAT_ECV, true),
        (.FEAT_GCS, false),
    (.FEAT_GTG, true), (.FEAT_HAFDBS, true), (.FEAT_HAFT, false), (.FEAT_HCX, true), (.FEAT_HPDS,
        true),
    (.FEAT_HPMN0, true), (.FEAT_LPA, false), (.FEAT_LPA2, false), (.FEAT_LSMAOC, false), (.FEAT_LVA,
        false),
    (.FEAT_LVA3, false), (.FEAT_MEC, false), (.FEAT_MPAMv0p1, false), (.FEAT_MPAMv1p1, true),
        (.FEAT_MTE, true),
    (.FEAT_MTE2, false), (.FEAT_MTE4, false), (.FEAT_MTE_PERM, false), (.FEAT_NMI, false),
        (.FEAT_PAN, true),
    (.FEAT_PAN3, true), (.FEAT_PAuth, true), (.FEAT_PMUv3, true), (.FEAT_PMUv3_ICNTR, false),
        (.FEAT_PMUv3p1, true),
    (.FEAT_PMUv3p5, true), (.FEAT_PMUv3p7, true), (.FEAT_RAS, true), (.FEAT_RME, false),
        (.FEAT_S1PIE, false),
    (.FEAT_S1POE, false), (.FEAT_S2FWB, true), (.FEAT_S2PIE, false), (.FEAT_S2POE, false),
        (.FEAT_SCTLR2, false),
    (.FEAT_SEL2, true), (.FEAT_SME, false), (.FEAT_SME_FA64, false), (.FEAT_SPE, true),
        (.FEAT_SPEv1p1, true),
    (.FEAT_SPEv1p2, true), (.FEAT_SPEv1p4, false), (.FEAT_SSBS, true), (.FEAT_SVE, true),
        (.FEAT_TCR2, false),
    (.FEAT_THE, false), (.FEAT_TME, false), (.FEAT_TTCNP, true), (.FEAT_TTST, true), (.FEAT_UAO,
        true),
    (.FEAT_VHE, true), (.FEAT_VMID16, true), (.FEAT_XNX, true), (.FEAT_XS, true)]

/-- The feature hypotheses: every feature translation reads has its GB10 value. -/
def TranslateFeatureHyps (r : Regs) : Prop := ∀ p ∈ translateFeatures, featureAt r p.1 = p.2

/-- The decidable form, for kernel checks on a concrete register file. -/
def translateFeaturesOk (r : Regs) : Bool := translateFeatures.all fun p => featureAt r p.1 == p.2

end IsaWitness.Std.Mem
