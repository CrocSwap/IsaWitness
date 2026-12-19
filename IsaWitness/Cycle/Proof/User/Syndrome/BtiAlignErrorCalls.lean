/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `BtiAlignErrorCalls` — lifting taken-exception calls to `RunOK2` -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Generic taken-exception lifter for BTI, alignment, SP-alignment, PAC, and system traps. -/
theorem takenCall_projection {α : Type} {I Is Iw : State → Prop} {sX s : State}
    {c : Call α} (h : ExecInvP I sX s)
    (htaken : ∃ t, (c.run : SailM α) s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((c.run : SailM α) s) := by
  obtain ⟨t, hrun, hep, hproj⟩ := htaken
  exact runOK2P_of_taken hrun fun _ => ⟨hep, hproj.trans h.2⟩

/-- Specialization of `takenCall_projection` for `Call.exc (.branchTargetException va)`. -/
theorem btiCall_projection_of_entry {I Is Iw : State → Prop} {sX s : State}
    (h : ExecInvP I sX s) (va : BitVec 52)
    (htaken : ∃ t, (Call.exc (.branchTargetException va)).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc (.branchTargetException va)).run s) :=
  takenCall_projection h htaken

/-- Specialization of `takenCall_projection` for `Call.exc .spAlignmentFault`. -/
theorem spAlignmentFault_projection_of_entry {I Is Iw : State → Prop} {sX s : State}
    (h : ExecInvP I sX s)
    (htaken : ∃ t, (Call.exc .spAlignmentFault).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc .spAlignmentFault).run s) :=
  takenCall_projection h htaken

/-- Specialization of `takenCall_projection` for `Call.exc (.alignmentAbort va acc)`. -/
theorem alignmentAbort_projection_of_entry {I Is Iw : State → Prop} {sX s : State}
    (h : ExecInvP I sX s) (va : BitVec 64) (acc : AccessDescriptor)
    (htaken : ∃ t, (Call.exc (.alignmentAbort va acc)).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc (.alignmentAbort va acc)).run s) :=
  takenCall_projection h htaken

end IsaWitness.Cycle.Proof.User.Syndrome
