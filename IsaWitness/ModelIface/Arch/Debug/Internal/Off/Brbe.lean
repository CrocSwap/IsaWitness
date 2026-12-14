/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section

/-! # Debug/profiling off: `BRBEBranch` is quiet (O1, `brbeBranch`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

private def choiceStateProj (s : State) := s.choiceState

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
source_projection_frame branchRecordAllowed0_cs :
  (fun (_ : Unit) => BranchRecordAllowed 0#2) using choiceStateProj

theorem brbe_spec (s : State)
    (h : Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false)
    (bt : BranchType) (c : Bool) (tgt : BitVec 64) :
    ∃ u : State, BRBEBranch bt c tgt s = .ok () { u with
        regs := Register.__last_branch_valid.set false u.regs } ∧
      u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags ∧ u.events = s.events ∧
      BranchRecordAllowed s.regs.PSTATE.EL s = .ok false u := by
  obtain ⟨u, hu, hregs, hmem, htags, hev⟩ := h s ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨u, ?_, hregs, hmem, htags, hev, hu⟩
  unfold BRBEBranch
  simp only [bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    Register.PSTATE, Register.__last_branch_valid, pure, EStateM.pure, hu,
    Bool.false_eq_true, ite_false]

theorem brbe_quiet (s : State) (h : Off s) (hu : UserCtx s)
    (bt : BranchType) (c : Bool) (tgt : BitVec 64) :
    Quiet (BRBEBranch bt c tgt) s () := by
  obtain ⟨u, hrun, hregs, hmem, htags, hev, hbra⟩ := brbe_spec s h.brbeOff bt c tgt
  rw [hu.el0] at hbra
  have hcs : u.choiceState = s.choiceState :=
    success_projection choiceStateProj _ (branchRecordAllowed0_cs ()) s u false hbra
  refine ⟨_, hrun, hmem, htags, hev, hcs, ?_⟩
  rw [hregs]
  footprint_frame

end IsaWitness.Std.Debug.Off
