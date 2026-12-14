/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.SeeFramesDebugOff

public section
/-! # [X] `SeeFramesDebugOff` export (D989)

Exports `see_frames_keeps_debugOff` for `Release` consumption (additive non-`[F]` export,
discharges `SeeRetryInv.SeeFramesDebugOff`). -/
set_option autoImplicit false

namespace IsaWitness.Export.SeeFramesDebugOff
open IsaWitness.Std

theorem see_frames_keeps_debugOff
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    (s : State) (g : ArmFull.Regs → ArmFull.Regs)
    (hfr : Footprint.Frames [.bInt .SEE] g) (h : Debug.Off s) :
    Debug.Off { s with regs := g s.regs } :=
  IsaWitness.ModelIface.Step.SeeFramesDebugOff.see_frames_keeps_debugOff_pf s g hfr h

end IsaWitness.Export.SeeFramesDebugOff
