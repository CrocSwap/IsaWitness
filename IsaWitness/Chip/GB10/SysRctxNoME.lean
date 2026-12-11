/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheQueryNoME
public import IsaWitness.Chip.GB10.SysRctxOutcome
import all IsaWitness.Chip.GB10.SysRctxOutcome
import all IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
local macro "rctx_noME_steps" base:ident ph:ident enc:ident shape:ident rt:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine FramedNoME.bind $base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; apply FramedNoME.branch)
    | (ev_head Pure.pure; exact FramedNoME.query _ _ (fun _ => ⟨_, _, rfl, rfl⟩))
    | (ev_head ArmFull.readReg; exact FramedNoME.query _ _ (fun _ => ⟨_, _, rfl, rfl⟩))
    | (ev_head EL2Enabled; exact FramedNoME.query _ _ (fun s => ⟨_, _, Regime.el2Enabled_run s, Regime.el2Enabled_regs s⟩))
    | (ev_head HaveEL; exact FramedNoME.query _ _ (fun s => ⟨_, _, Exception.haveEL_run _ s, rfl⟩))
    | (ev_head X_read; exact FramedNoME.query _ _ (fun s => ⟨_, _, IsaWitness.Std.Regs.x_read64_total_spec _ s ($rt).isLt, rfl⟩))
    | (ev_head IsFeatureImplemented; exact FramedNoME.query _ _ (fun s => ⟨_, _, Exception.isFeatureImplemented_run _ s, rfl⟩))
    | (ev_head AArch64_RestrictPrediction; exact restrictPredictionNoME $base $ph $shape _ _)
    | (ev_head AArch64_SystemAccessTrap; first
        | exact FramedNoME.systemTrap $base EL1 $ph $enc $shape (Or.inl rfl)
        | exact FramedNoME.systemTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl))
        | exact FramedNoME.systemTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl))))

private theorem cfpNoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedNoME base (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm rt.toNat) := by
  unfold CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1
  rctx_noME_steps base phase latch shape rt

private theorem dvpNoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedNoME base (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm rt.toNat) := by
  unfold DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
  rctx_noME_steps base phase latch shape rt

private theorem cppNoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedNoME base (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm rt.toNat) := by
  unfold CPP_RCTX_SysOpsWrite_40a73711d28892b9
  rctx_noME_steps base phase latch shape rt

private theorem cospNoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedNoME base (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm rt.toNat) := by
  unfold COSP_RCTX_SysOpsWrite_575f6b74afb13f3b
  rctx_noME_steps base phase latch shape rt


open IsaWitness.Std.Forms.System

private theorem rctxRawOfKey (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysRctxKeys) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) :
    NoME (Sys.execute x) s := by
  simp only [sysRctxKeys, rctxRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sel
  rcases sel with a | b | c | d
  · have ran := (cfpNoME s s.regs.PSTATE.EL 1#2 3#3 7#4 4#3 3#4 x.rt phase latch shape s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 3#4, 4#3) x.rt)) s at ran
    rw [← a] at ran
    exact ran
  · have ran := (dvpNoME s s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 3#4 x.rt phase latch shape s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 3#4, 5#3) x.rt)) s at ran
    rw [← b] at ran
    exact ran
  · have ran := (cppNoME s s.regs.PSTATE.EL 1#2 3#3 7#4 7#3 3#4 x.rt phase latch shape s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 3#4, 7#3) x.rt)) s at ran
    rw [← c] at ran
    exact ran
  · have ran := (cospNoME s s.regs.PSTATE.EL 1#2 3#3 7#4 6#3 3#4 x.rt phase latch shape s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 3#4, 6#3) x.rt)) s at ran
    rw [← d] at ran
    exact ran

theorem gb10_sys_rctx_noME {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysRctxKeys) (ready : UserReady Sys.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  exact ⟨rctxRawOfKey x after sel ph enc cfg, (sysRctx_execute x after sel ph enc cfg).2.1⟩

end IsaWitness.Chip.GB10
end
