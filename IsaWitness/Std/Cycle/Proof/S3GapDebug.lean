module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable

/-! # Gap 13 (`debugCalls`) at `PartTakenQ`

Both `DebugOp`s are unreachable at a call state: `PartTakenQ` asks `haltedAt u = true` (DCPS) or
`HaltControl.hde u = true` (HLT), while `ExecInvW` gives `StepReady u`, under which the PE is not halted and
`EDSCR.HDE = 0` (`haltedAt_false_of_stepReady`, `hde_false_of_stepReady`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.System

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem debugCalls_gap {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp) :
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    PartTakenQ u (.debug op) →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u) := by
  intro _ _ _ hI hq
  have hW : ExecW sX u := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hst : StepReady u := ((cycleExecReady_iff u).1 (execW_iff.1 hW).1).1
  cases op with
  | changeState t =>
    have h : haltedAt u.regs = true := hq
    rw [haltedAt_false_of_stepReady hst] at h; cases h
  | haltInstruction =>
    have h : HaltControl.hde u.regs = true := hq
    rw [hde_false_of_stepReady hst] at h; cases h

end

end IsaWitness.Std.Cycle.Proof
