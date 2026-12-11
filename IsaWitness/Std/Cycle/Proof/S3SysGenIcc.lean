/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Kit.Memory.Internal.Security
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.Run

/-!
# S3: `ICC_SRE_EL1_read` for the system-register generator

`ICC_SRE_EL1_read` draws an unknown value, asks whether EL3 uses AArch32 (only then does it consult the security
state), and reads `ICC_SRE_EL1_S` or `ICC_SRE_EL1_NS`. At a strong EL0 state no EL above EL0 uses AArch32, so the
security-state query is never reached; both reads are plain register reads.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

/-- A step that runs to a register/memory/tag-preserving state from every strong state. -/
private theorem ps_of_sameW {W : Footprint} {sX : IsaWitness.Std.State} {α : Type} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) :
    Ps W sX m := fun s hs => by
  obtain ⟨v, t, hrun, hr, hm, ht⟩ := h s hs
  rw [hrun]
  exact execInvW_same hr hm ht hs

/-- `ICC_SRE_EL1_read` keeps the strong mode. -/
theorem iccSreEl1Read_ps {W : Footprint} {sX : IsaWitness.Std.State} : Ps W sX (ICC_SRE_EL1_read ()) := by
  unfold ICC_SRE_EL1_read undefined_ICC_SRE_EL1_Type
  refine ps_bind (ps_bind (ps_occLabel _) fun _ => ?_) fun _ => ?_
  · exact ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
  · refine ps_bind (ps_of_sameW fun s hs => ?_) fun _ => ps_ite _ (ps_readReg _) (ps_readReg _)
    have h32 := ((cycleExecReady_iff s).1 hs.1.1.1).1.user.noAArch32Above
    have hfr := IsaWitness.Std.Translate.Proof.elUsing_frame EL3 s
    refine ⟨false, (Regime.elUsing EL3 s).2, ?_, hfr.1, hfr.2.1, hfr.2.2.2.2.2.2⟩
    rw [Regime.bind_okS (Regime.elUsing_run EL3 s Regime.el3_ne), Mem.elUsing3_false s h32]
    rfl

/-- Call-site form for the system-register generator. -/
theorem SysGen.okS.ArmFull.Functions.ICC_SRE_EL1_read {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (ICC_SRE_EL1_read u) :=
  iccSreEl1Read_ps

/-- From a strong state the read succeeds. -/
private theorem iccSreEl1Read_ok {W : Footprint} {sX : IsaWitness.Std.State} (s : IsaWitness.Std.State)
    (hs : ExecInvW W sX s) : ∃ v t, ICC_SRE_EL1_read () s = .ok v t := by
  have h32 := ((cycleExecReady_iff s).1 hs.1.1.1).1.user.noAArch32Above
  unfold ICC_SRE_EL1_read undefined_ICC_SRE_EL1_Type
  obtain ⟨d, s1, hd, f1⟩ : ∃ v t, (PreSail.occLabel 2386 >>= fun l =>
      (undefined_bitvector_at (l.child 0) 64 : SailM (BitVec 64))) s = .ok v t ∧
      IsaWitness.Std.Translate.Proof.Frame s t := ⟨_, _, rfl, IsaWitness.Std.Translate.Proof.frame_bump 2386 s⟩
  rw [Regime.bind_okS hd]
  have h32' : Regime.noAArch32Above s1.regs := f1.1 ▸ h32
  simp only [bind_assoc]
  rw [Regime.bind_okS (Regime.elUsing_run EL3 s1 Regime.el3_ne), Mem.elUsing3_false s1 h32']
  exact ⟨_, _, rfl⟩

/-- Satisfiability witness for the full hypothesis set (the pilot state, `W = [SEE]`), with the read's run. -/
theorem s3_iccSreEl1Read_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX sX ∧
      (∃ v t, ICC_SRE_EL1_read () sX = .ok v t) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (ICC_SRE_EL1_read () sX) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  exact ⟨_, _, hW, ha64, hStart, iccSreEl1Read_ok _ hStart, iccSreEl1Read_ps _ hStart⟩


end

end IsaWitness.Std.Cycle.Proof
