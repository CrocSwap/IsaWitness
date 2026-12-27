/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.KitLdpPostDefs

/-! Register reads of a program under a kernel that runs at EL2.

With such a kernel, `SCTLR_EL2` and `TCR_EL2` control EL0, and `SCTLR_EL1` and `TCR_EL1` do not.
A program model still names all four, because it also covers a kernel at EL1. Here two runs are
compared only at states where EL2 is in control. The two EL1 registers may then differ, for example
because a virtual machine ran in between. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.SimdAccess
open IsaWitness.Forms.Impl.BtiStep (bumps decodePrefix)
open IsaWitness.Forms.Impl.EodCases (eodW)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
set_option maxRecDepth 20000

/-! ### Programs that do not look at the two registers -/

theorem pick {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {l : Loc} (hl : l ∈ ls) :
    Agree [l] r r' := by
  simpa [Agree] using h l hl

end IsaWitness.Release.Export.Interrupt
end
