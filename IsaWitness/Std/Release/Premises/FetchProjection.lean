/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.Arch.Fetch.FetchStmt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Kit.Closure.WKeep (W)
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

theorem projRegs_of_reachFetch {s s4 : State} {drawn : __InstrEnc × BitVec 32}
    (step : StepReady s) (h : ReachFetch s s4 drawn) : projRegs s4 = projRegs s := by
  obtain ⟨req, s0, s1, s2, s3, hd, hp, hr, hu, ha⟩ := h
  have e := cycleDraws_state hd
  subst s0
  have eq := (takePending_false_same step.user.aarch64 hp).1
  have h1 := takePending_false_stepReady step hp
  rw [resetCheck_notReset s1 h1.btt] at hr
  cases hr
  have h3 := CyclePrefix.userPrefix_state h1.cycle.edesrZero hu
  have ready : StepReady s3 := by rw [h3]; exact CyclePrefix.stepReady_Pipe _ h1
  have h4 := (EStateM.Result.ok.inj (ha.symm.trans (userFetchAddr_run s3 ready.user.aarch64))).2
  rw [h4, h3]
  exact (show _ = projRegs s1 from rfl).trans (projRegs_congr eq)

theorem projRegs_of_reachExec {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (h : S3HypBase inv s c acc) (reach : ReachExec s sF sX drawn w) :
    projRegs sX = projRegs s := by
  obtain ⟨s4, h4, hf, hm⟩ := reach
  obtain ⟨_, -, regs, step, -⟩ := fetchInstr_ok_facts inv s c acc h h.hnoReset h.noResidual
    h.hnoIllegal h.syncCfg h.nonSecure s4 drawn h4 _ _ hf
  let p := fun r : Regs => projRegs { s with regs := r }
  have stable : SetupStable p := by constructor <;> intros <;> rfl
  have he := userMid_stable stable sF .__A64 w step hm
  rw [regs] at he
  exact he.trans ((stable.fetch s4 _).trans
    (projRegs_of_reachFetch (s4 := s4) (userReadyCycle_to_stepReady h.ready h.hnoReset) h4))

end
end IsaWitness.Std.Release
