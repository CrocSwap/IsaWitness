/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.BtiEntryProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem btiCall_projection {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : ExecInvP W sX s) (va : BitVec 52) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc (.branchTargetException va)).run s) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 h.1).1).1
  obtain ⟨t, taken, ep, _, _, proj, _⟩ := btiEntry_projection hw va
  change (Call.exc (.branchTargetException va)).run s = _ at taken
  rw [taken]
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP h)⟩⟩

end
end IsaWitness.Std.Cycle.Proof
