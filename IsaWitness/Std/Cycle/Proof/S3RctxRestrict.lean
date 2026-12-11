/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbHint
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3EsbHint
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import Lean
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Arch.Translate.Internal.Run

/-!
# S3: `AArch64_RestrictPrediction` at EL0

At an EL0 strong state, `AArch64_RestrictPrediction val r` writes nothing: every path either returns, or leaves
through `EndOfInstruction` (`Error_ExceptionTaken` with no exception entry), and either way moves only occurrence
counters. The four RCTX system operations (CFP/CPP/DVP/COSP) reach it after `X_read`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

variable {W : Footprint} {sX : IsaWitness.Std.State}

attribute [local irreducible] DQ

/-! ## The four RCTX operations at call level (`CallTaken`) -/

/-- From a strong state whose registers satisfy `P`, the run is a call-level (`CallTaken`) run. -/
private def EP (W : Footprint) (sX : IsaWitness.Std.State) (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (m s)

private theorem ep_bind {α β : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, EP W sX (fun r => P r ∧ f r = v) (k v)) : EP W sX P (m >>= k) := fun s hs hP => by
  obtain ⟨t, hr, hf⟩ := hm s hs
  rw [IsaWitness.Std.Regime.bind_okS hr]
  exact hk (f s.regs) t (execInvW_frame hf hs) ⟨hf.1 ▸ hP, by rw [hf.1]⟩

private theorem ep_ite {α : Type} {P : Regs → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → EP W sX P a) (h2 : c = false → EP W sX P b) : EP W sX P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem ep_absurd {α : Type} {P : Regs → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : EP W sX P m :=
  fun s hs hP => (h s hs hP).elim

private theorem el2Enabled_fst {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) :
    (Regime.el2Enabled s).1 = SimdAccess.el2At s.regs := by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  rw [SimdAccess.el2EnabledSites s hU.noAArch32Above hU.aa64el0]

private theorem ep_trap1 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop} :
    EP W sX P (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := fun s hs _ =>
  runOK2_weaken_taken (fun _ => callTaken_of_done)
    (systemAccessTrap_runOK2 hW ha64 hs EL1 _ (Or.inr (Or.inr rfl)) (Or.inl rfl))

private theorem ep_trap2 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop}
    (hP : ∀ r, P r → SimdAccess.el2At r = true) :
    EP W sX P (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) := fun s hs hPs =>
  runOK2_weaken_taken (fun _ => callTaken_of_done)
    (systemAccessTrap_runOK2 hW ha64 hs EL2 _ (Or.inr (Or.inr rfl))
      (Or.inr ⟨rfl, by rw [el2Enabled_fst hs]; exact hP _ hPs⟩))

private theorem ep_rp {P : Regs → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (r : RestrictType) :
    EP W sX P (X_read t 64 >>= fun v => AArch64_RestrictPrediction v r) := fun s hs _ => by
  obtain ⟨v, hv⟩ := SysOpsW.x_read_ok t ht s
  rw [SysOpsW.bind_ok' hv]
  obtain ⟨u, hr, hf⟩ := eq_restrictPrediction (W := W) (sX := sX) v r s hs
  have hu := execInvW_frame hf hs
  rcases hr with ⟨_, h⟩ | h
  · rw [h]; exact hu
  · rw [h]; exact SysOpsW.runOK2_eoi hu

private theorem ep_run {P : Regs → Prop} {α : Type} {m : SailM α} (h : EP W sX P m) :
    ∀ s, ExecInvW W sX s → P s.regs → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (m s) := h

attribute [local irreducible] EP

macro "ep_rctx" hW:term:max ha64:term:max ht:term:max : tactic => `(tactic| (
  simp only []
  apply ep_bind (rq_readReg _); intro p
  repeat (apply ep_bind (rq_readReg _); intro _)
  refine ep_ite _ (fun hEl => ?_) (fun hEl => ep_absurd fun s hs hP => ?_)
  rotate_left
  · have h0 := el0_of_execInvW hs
    simp only [beq_eq_false_iff_ne] at hEl
    exact hEl (hP.1.1.1.1.1.1.2 ▸ h0)
  repeat' (first
    | exact ep_rp _ $ht _
    | exact ep_trap1 $hW $ha64
    | (apply ep_trap2 $hW $ha64; intro r hP; simp_all [Bool.and_eq_true]; done)
    | (apply ep_bind (hm := by rq_all))
    | (refine ep_ite _ (fun _ => ?_) (fun _ => ?_))
    | intro _)))

namespace SysOpsW

/-- **CFP RCTX at EL0, call level**: the EnRCTX traps (EL1, or EL2), else `X_read` and the prediction restriction
(`.ok` or the early end), writing nothing. -/
theorem opsWe.cfpRctx (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm t s) := fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1
  ep_rctx hW ha64 ht

/-- **DVP RCTX at EL0, call level** (same shape as `opsWe.cfpRctx`). -/
theorem opsWe.dvpRctx (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm t s) := fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
  ep_rctx hW ha64 ht

/-- **CPP RCTX at EL0, call level** (same shape as `opsWe.cfpRctx`). -/
theorem opsWe.cppRctx (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm t s) := fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold CPP_RCTX_SysOpsWrite_40a73711d28892b9
  ep_rctx hW ha64 ht

/-- **COSP RCTX at EL0, call level** (same shape as `opsWe.cfpRctx`). -/
theorem opsWe.cospRctx (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm t s) := fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold COSP_RCTX_SysOpsWrite_575f6b74afb13f3b
  ep_rctx hW ha64 ht

/-- Satisfiability of the RCTX hypothesis set (`WriteFpOK W`, `nRW = 0`, `0 ≤ t ≤ 31`, a strong start state), with
all four call-level conclusions at it. -/
theorem s3_rctxOps_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State) (t : Int),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ (0 ≤ t ∧ t ≤ 31) ∧ ExecInvW W sX sX ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 0 3 3 7 4 3 t sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c 0 3 3 7 5 3 t sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (CPP_RCTX_SysOpsWrite_40a73711d28892b9 0 3 3 7 7 3 t sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b 0 3 3 7 6 3 t sX) := by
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
  have ht : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 31 := by decide
  exact ⟨_, _, 0, hW, ha64, ht, hStart,
    opsWe.cfpRctx hW ha64 _ _ _ _ _ _ 0 ht _ hStart, opsWe.dvpRctx hW ha64 _ _ _ _ _ _ 0 ht _ hStart,
    opsWe.cppRctx hW ha64 _ _ _ _ _ _ 0 ht _ hStart, opsWe.cospRctx hW ha64 _ _ _ _ _ _ 0 ht _ hStart⟩

end SysOpsW


end
end IsaWitness.Std.Cycle.Proof
