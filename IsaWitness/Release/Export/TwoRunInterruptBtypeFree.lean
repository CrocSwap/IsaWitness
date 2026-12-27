/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunInterruptHostReads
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

/-! Programs that do not read `PSTATE.BTYPE`. An indirect branch leaves BTYPE nonzero for the first
instruction of the function it enters. A data abort of that instruction may save BTYPE 0, so the
retry starts with another BTYPE than the first attempt. The body of the instruction ignores the
difference: BTYPE can be removed from its read list. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem copy_btype {l : Loc} (ne : l ≠ .pstate .BTYPE) (r t : Regs) :
    (l.copy r t).PSTATE.BTYPE = t.PSTATE.BTYPE := by
  cases l with
  | pstate f => cases f <;> first | rfl | exact (ne rfl).elim
  | field f => cases f <;> rfl
  | _ => rfl

/-- Check a closed program node by node. Each function ignores BTYPE by computation. -/
macro "btype_program" : tactic => `(tactic|
  repeat' first
    | exact fun _ _ => rfl
    | exact fun _ _ _ => rfl
    | exact BtypeFree.done
    | decide +kernel
    | apply BtypeFree.setRegs
    | apply BtypeFree.bump
    | apply BtypeFree.skip
    | apply BtypeFree.peek
    | apply BtypeFree.choose
    | apply BtypeFree.test
    | apply BtypeFree.call
    | apply BtypeFree.raise
    | split
    | intro _)

end IsaWitness.Release.Export.Interrupt
end
