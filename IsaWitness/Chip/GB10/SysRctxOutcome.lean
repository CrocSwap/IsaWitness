/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Chip.GB10.SystemTrapPhaseFrame
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
local macro "rctx_steps" base:ident ph:ident enc:ident shape:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine framedBind $base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; apply framedIte)
    | (ev_head Pure.pure; exact framedPure _ _ $ph)
    | (ev_head ArmFull.readReg; exact framedRead _ _ $ph)
    | (ev_head EL2Enabled; exact framedEL2Enabled _ $ph)
    | (ev_head HaveEL; exact framedHaveEL _ _ $ph)
    | (ev_head X_read; exact framedXRead _ _ $ph)
    | (ev_head IsFeatureImplemented; exact framedFeature _ _ $ph)
    | (ev_head AArch64_RestrictPrediction; exact ofFrame _ _ $ph (rctx_regsOf _ _) (rctx_clean _ _))
    | (ev_head AArch64_SystemAccessTrap; first
        | exact systemPhaseTrap $base EL1 $ph $enc $shape (Or.inl rfl)
        | exact systemPhaseTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl))
        | exact systemPhaseTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl))))

private theorem cfpReady (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedAction base (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm rt.toNat) := by
  unfold CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1
  rctx_steps base phase latch shape

private theorem dvpReady (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedAction base (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm rt.toNat) := by
  unfold DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
  rctx_steps base phase latch shape

private theorem cppReady (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedAction base (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm rt.toNat) := by
  unfold CPP_RCTX_SysOpsWrite_40a73711d28892b9
  rctx_steps base phase latch shape

private theorem cospReady (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) :
    FramedAction base (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm rt.toNat) := by
  unfold COSP_RCTX_SysOpsWrite_575f6b74afb13f3b
  rctx_steps base phase latch shape

open IsaWitness.Std.Forms.System
private abbrev SystemKey := BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3
private def sysFieldsAt (k : SystemKey) (rt : BitVec 5) : Sys.Fields := ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, rt⟩
private structure RctxRow where
  key : SystemKey
  outcome : ∀ (rt : BitVec 5) (s : State), CycleExecReady s → ThisInstrA64 s.regs → VheWitnessShape s →
    DecoderOutcome (Sys.execute (sysFieldsAt key rt)) s
private def rctxRows : List RctxRow := [
  ⟨(3#3, 7#4, 3#4, 4#3), fun rt s phase latch shape =>
    (cfpReady s s.regs.PSTATE.EL 1#2 3#3 7#4 4#3 3#4 rt phase latch shape s rfl).1⟩,
  ⟨(3#3, 7#4, 3#4, 5#3), fun rt s phase latch shape =>
    (dvpReady s s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 3#4 rt phase latch shape s rfl).1⟩,
  ⟨(3#3, 7#4, 3#4, 7#3), fun rt s phase latch shape =>
    (cppReady s s.regs.PSTATE.EL 1#2 3#3 7#4 7#3 3#4 rt phase latch shape s rfl).1⟩,
  ⟨(3#3, 7#4, 3#4, 6#3), fun rt s phase latch shape =>
    (cospReady s s.regs.PSTATE.EL 1#2 3#3 7#4 6#3 3#4 rt phase latch shape s rfl).1⟩
]
def sysRctxKeys : List (BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) := rctxRows.map (·.key)
theorem sysRctx_execute (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysRctxKeys) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) : DecoderOutcome (Sys.execute x) s := by
  obtain ⟨r, _, eq⟩ := List.mem_map.mp sel
  have ran := r.outcome x.rt s phase latch shape
  rw [eq] at ran
  exact ran

/-- Decode a selected SYS context instruction through its ordinary path or its taken BTI edge. -/
theorem gb10_sysRctx_selected {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysRctxKeys)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  exact sysRctx_execute x after selected (cycleExecReady_see s Sys.form.seeIndex phase)
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)) (vheShape_sysSee s shape)

end IsaWitness.Chip.GB10
end
