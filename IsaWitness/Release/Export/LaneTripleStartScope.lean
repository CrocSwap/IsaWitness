/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleStart
public import IsaWitness.Release.Export.Proof.Structure.LaneTripleCycle
import IsaWitness.ModelIface.Step.Export.UserZScope
public import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

/-! # User Lane L5D (`#373` `LaneTripleStart`): `tripleStart` preserves 357S premises & `CfgScope` -/

open IsaWitness.Release.Export.Assumptions.ChipPremises (aa64el0 census el3SysTrapRes0 gcsEnRes0 implementationParameters intCfg ls64Dep mte4PAuth2 noAArch32Above noMteStoreOnly nonSecure securityEncoding)
open IsaWitness.Release.Export.Assumptions.RunPremises (aarch64 el0 hacc hnoIllegal hnoReset noResidual noTx seeClean tr)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Structure IsaWitness.Release.Export.Proof.Structure
open IsaWitness.ModelIface.Step.Export.UserZScope
open IsaWitness.Std.Kit.Closure.WKeep (W)

namespace IsaWitness.Release.Export.LaneTripleStartScope
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- `tripleStart base v0 v1` preserves `CfgScope` for all `(v0, v1) : BitVec 128 × BitVec 128`. -/
theorem tripleStart_cfgScope {base : State} (h : CfgScope base) (v0 v1 : BitVec 128) :
    CfgScope (tripleStart base v0 v1) := h

end IsaWitness.Release.Export.LaneTripleStartScope
end
