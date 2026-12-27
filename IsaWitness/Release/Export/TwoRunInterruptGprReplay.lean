/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunInterruptDescriptor
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostFacts
public import IsaWitness.Release.Export.KitLoadUSp
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunInterruptHostReads
public import IsaWitness.Release.Export.TwoRunMemPolicy

/-! Independent draws at a GPR descriptor node. The peek after the
skip depends on the seed, so only the body after that peek is replayed
with the ordinary descriptor rule. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPRProg accSites accGPR0)
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}
  {G : Regs → Prop} {op : MemOp}
  {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

theorem skipMem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

end IsaWitness.Release.Export.Interrupt.Replay
end
