/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Export.DeploymentFacts
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
/-!
# The card's chip-feature premise holds at the v1 witness state (D2060 witness audit)

phasec `TrustV.feat` asks `featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true`.
It holds at `V1Witness`'s concrete state `V1W11M.stM` (W11's state), which satisfies
`MatchesChipFull gb10`
(`st_matched`): both features are implemented on every GB10 core (`GB10Data`), so `gb10Feat`
gives them at any matching state. This is a non-vacuity witness, not a new premise.
-/
@[expose] public section
namespace IsaWitness.Release.Export.OS.Standard.V1FeatWitness
open IsaWitness.Chip.GB10 (core gb10Feat)
set_option autoImplicit false

/-- FEAT_DIT and FEAT_SSBS are implemented on every GB10 core. -/
theorem gb10_dit_ssbs_all : ∀ i : Fin IsaWitness.Chip.GB10.gb10.peCount,
    (core i).implemented .FEAT_DIT = some true ∧ (core i).implemented .FEAT_SSBS = some true := by
  decide

end IsaWitness.Release.Export.OS.Standard.V1FeatWitness
