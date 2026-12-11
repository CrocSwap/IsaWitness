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
public import IsaWitness.Chip.GB10.GcsOff

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
private theorem gcsss1_end (v : BitVec 64) (s : State) (phase : CycleExecReady s)
    (m : MatchesChipFull gb10 s.regs) (off : Gb10ScrGcsEnRes0 s) :
    GCSSS1 v s = .error (.User (.Error_ExceptionTaken ())) s := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have disabled := gcsEnabled_gb10_off s.regs.PSTATE.EL s m off user.aarch64 (by rw [user.el0]; decide)
  change EStateM.bind (GCSEnabled s.regs.PSTATE.EL) _ s = _
  simp only [EStateM.bind, disabled]
  rfl

private theorem gcspushm_end (v : BitVec 64) (s : State) (phase : CycleExecReady s)
    (m : MatchesChipFull gb10 s.regs) (off : Gb10ScrGcsEnRes0 s) :
    GCSPUSHM v s = .error (.User (.Error_ExceptionTaken ())) s := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have disabled := gcsEnabled_gb10_off s.regs.PSTATE.EL s m off user.aarch64 (by rw [user.el0]; decide)
  change EStateM.bind (GCSEnabled s.regs.PSTATE.EL) _ s = _
  simp only [EStateM.bind, disabled]
  rfl

private theorem framedGcsEnd (base : State) (a : SailM Unit) (phase : CycleExecReady base)
    (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base)
    (ends : ∀ s, CycleExecReady s → MatchesChipFull gb10 s.regs → Gb10ScrGcsEnRes0 s →
      a s = .error (.User (.Error_ExceptionTaken ())) s) : FramedAction base a := by
  intro s same
  have current := Decode.cycleExecReady_sameRegs same phase
  have offS : Gb10ScrGcsEnRes0 s := by
    apply (gb10ScrGcsEnRes0_iff s).2
    rw [same]
    exact (gb10ScrGcsEnRes0_iff base).1 off
  have actual := ends s current (same.symm ▸ shape.hardware.full) offS
  refine ⟨cycleDecodeOutcome_of_taken actual (exec_to_end current), ?_⟩
  intro v t ok
  rw [actual] at ok
  cases ok

local macro "gcs_steps" base:ident ph:ident enc:ident shape:ident off:ident : tactic =>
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
    | (ev_head GCSSS1; exact framedGcsEnd $base _ $ph $shape $off (gcsss1_end _))
    | (ev_head GCSPUSHM; exact framedGcsEnd $base _ $ph $shape $off (gcspushm_end _))
    | (ev_head X_read; exact framedXRead _ _ $ph)
    | (ev_head IsFeatureImplemented; exact framedFeature _ _ $ph)
    | (ev_head AArch64_RestrictPrediction; exact ofFrame _ _ $ph (rctx_regsOf _ _) (rctx_clean _ _))
    | (ev_head AArch64_SystemAccessTrap; first
        | exact systemPhaseTrap $base EL1 $ph $enc $shape (Or.inl rfl)
        | exact systemPhaseTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl))
        | exact systemPhaseTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl))))

private theorem gcsss1Source (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base) :
    FramedAction base (GCSSS1_SysOpsWrite_5eb47650d9a586f4 el op0 op1 crn op2 crm rt.toNat) := by
  unfold GCSSS1_SysOpsWrite_5eb47650d9a586f4
  gcs_steps base phase latch shape off

private theorem gcspushmSource (base : State) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (rt : BitVec 5)
    (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) (off : Gb10ScrGcsEnRes0 base) :
    FramedAction base (GCSPUSHM_SysOpsWrite_7d31b427953fb1be el op0 op1 crn op2 crm rt.toNat) := by
  unfold GCSPUSHM_SysOpsWrite_7d31b427953fb1be
  gcs_steps base phase latch shape off

open IsaWitness.Std.Forms.System
private abbrev SystemKey := BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3
private def sysFieldsAt (k : SystemKey) (rt : BitVec 5) : Sys.Fields := ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, rt⟩
private structure GcsRow where
  key : SystemKey
  outcome : ∀ (rt : BitVec 5) (s : State), CycleExecReady s → ThisInstrA64 s.regs → VheWitnessShape s → Gb10ScrGcsEnRes0 s →
    DecoderOutcome (Sys.execute (sysFieldsAt key rt)) s
private def gcsRows : List GcsRow := [
  ⟨(3#3, 7#4, 7#4, 2#3), fun rt s phase latch shape off =>
    (gcsss1Source s s.regs.PSTATE.EL 1#2 3#3 7#4 2#3 7#4 rt phase latch shape off s rfl).1⟩,
  ⟨(3#3, 7#4, 7#4, 0#3), fun rt s phase latch shape off =>
    (gcspushmSource s s.regs.PSTATE.EL 1#2 3#3 7#4 0#3 7#4 rt phase latch shape off s rfl).1⟩
]
def sysGcsKeys : List (BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) := gcsRows.map (·.key)
theorem sysGcs_execute (x : Sys.Fields) (s : State)
    (sel : (x.op1, x.crn, x.crm, x.op2) ∈ sysGcsKeys) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) (off : Gb10ScrGcsEnRes0 s) : DecoderOutcome (Sys.execute x) s := by
  obtain ⟨r, _, eq⟩ := List.mem_map.mp sel
  have ran := r.outcome x.rt s phase latch shape off
  rw [eq] at ran
  exact ran

/-- Decode a selected SYS context instruction through its ordinary path or its taken BTI edge. -/
theorem gb10_sysGcs_selected {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysGcsKeys)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (off : Gb10ScrGcsEnRes0 s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  exact sysGcs_execute x after selected (cycleExecReady_see s Sys.form.seeIndex phase)
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)) (vheShape_sysSee s shape) (by
    apply (gb10ScrGcsEnRes0_iff _).2
    exact (gb10ScrGcsEnRes0_iff s).1 off)

end IsaWitness.Chip.GB10
end
