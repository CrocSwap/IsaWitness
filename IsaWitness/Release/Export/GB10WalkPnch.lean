/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Arch.Interface.Translate.Equiv
import IsaWitness.Chip.Export.DeploymentFacts
import IsaWitness.ModelIface.Arch.Export.WalkPnch
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

/-- On GB10 the PnCH check of `cfgAt` always passes: neither core type implements FEAT_THE. -/
theorem gb10WalkPnch {s : State} (m : MatchesChipFull gb10 s.regs) {r : Regime} {va : BitVec 64}
    {w : S1TTWParams} (hr : isV1Regime r = true)
    (h : runVal (AArch64_GetS1TTWParams r .SS_NonSecure va) s = some w) : w.pnch = 0#1 :=
  IsaWitness.Export.WalkPnch.walkPnch_zero hr
    (gb10Feat m .FEAT_THE false (fun i => by unfold core; split <;> rfl)) h

end IsaWitness.Release
