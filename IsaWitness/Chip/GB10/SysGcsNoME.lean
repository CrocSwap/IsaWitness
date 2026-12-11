/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemNoMEFrame
public import IsaWitness.Chip.GB10.SysGcsOutcome
import all IsaWitness.Chip.GB10.SysGcsOutcome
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
private theorem gcsNoME (base : State) (a : SailM Unit) (phase : CycleExecReady base)
    (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base)
    (ends : ∀ s, CycleExecReady s → MatchesChipFull gb10 s.regs → Gb10ScrGcsEnRes0 s →
      a s = .error (.User (.Error_ExceptionTaken ())) s) : FramedNoME base a := by
  apply FramedNoME.userError
  intro s same
  have current := Decode.cycleExecReady_sameRegs same phase
  have offS : Gb10ScrGcsEnRes0 s := by
    apply (gb10ScrGcsEnRes0_iff s).2
    rw [same]
    exact (gb10ScrGcsEnRes0_iff base).1 off
  exact ⟨_, s, ends s current (same.symm ▸ shape.hardware.full) offS⟩

local macro "gcs_noME_steps" base:ident ph:ident enc:ident shape:ident off:ident rt:ident : tactic =>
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
    | (ev_head GCSSS1; exact gcsNoME $base _ $ph $shape $off (gcsss1_end _))
    | (ev_head GCSPUSHM; exact gcsNoME $base _ $ph $shape $off (gcspushm_end _))
    | (ev_head X_read; exact FramedNoME.query _ _ (fun s => ⟨_, _, IsaWitness.Std.Regs.x_read64_total_spec _ s ($rt).isLt, rfl⟩))
    | (ev_head IsFeatureImplemented; exact FramedNoME.query _ _ (fun s => ⟨_, _, Exception.isFeatureImplemented_run _ s, rfl⟩))
    | (ev_head AArch64_SystemAccessTrap; first
        | exact FramedNoME.systemTrap $base EL1 $ph $enc $shape (Or.inl rfl)
        | exact FramedNoME.systemTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl))
        | exact FramedNoME.systemTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl))))

private theorem gcsss1NoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (_latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base) :
    FramedNoME base (GCSSS1_SysOpsWrite_5eb47650d9a586f4 el op0 op1 crn op2 crm rt.toNat) := by
  unfold GCSSS1_SysOpsWrite_5eb47650d9a586f4
  gcs_noME_steps base phase _latch shape off rt

private theorem gcspushmNoME (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base) :
    FramedNoME base (GCSPUSHM_SysOpsWrite_7d31b427953fb1be el op0 op1 crn op2 crm rt.toNat) := by
  unfold GCSPUSHM_SysOpsWrite_7d31b427953fb1be
  gcs_noME_steps base phase latch shape off rt


open IsaWitness.Std.Forms.System

private theorem gcsRawOfKey (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysGcsKeys) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) (off : Gb10ScrGcsEnRes0 s) :
    NoME (Sys.execute x) s := by
  simp only [sysGcsKeys, gcsRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sel
  rcases sel with a | b
  · have ran := (gcsss1NoME s s.regs.PSTATE.EL 1#2 3#3 7#4 2#3 7#4 x.rt phase latch shape off s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 7#4, 2#3) x.rt)) s at ran
    rw [← a] at ran
    exact ran
  · have ran := (gcspushmNoME s s.regs.PSTATE.EL 1#2 3#3 7#4 0#3 7#4 x.rt phase latch shape off s rfl).1
    change NoME (Sys.execute (sysFieldsAt (3#3, 7#4, 7#4, 0#3) x.rt)) s at ran
    rw [← b] at ran
    exact ran

theorem gb10_sys_gcs_noME {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysGcsKeys) (ready : UserReady Sys.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (off : Gb10ScrGcsEnRes0 s) : NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have off' : Gb10ScrGcsEnRes0 after := (gb10ScrGcsEnRes0_iff _).2 ((gb10ScrGcsEnRes0_iff s).1 off)
  have report := sysGcs_execute x after sel ph enc (vheShape_sysSee s shape) off'
  exact ⟨gcsRawOfKey x after sel ph enc (vheShape_sysSee s shape) off', report.2.1⟩

end IsaWitness.Chip.GB10
end
