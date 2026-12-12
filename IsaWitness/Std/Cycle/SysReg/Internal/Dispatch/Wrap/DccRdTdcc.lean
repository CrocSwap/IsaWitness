/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Arch.Exception.Internal.Run
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-! # DISPRES-90 W2 / D331: EL0 debug-comms READS never return normally under `TdccOnAt`

With `MDSCR_EL1.TDCC = 1` the EL0 reads of `DBGDTR_EL0` / `DBGDTRRX_EL0` trap, so the RXfull / `EDSCR`
post-processing in `AArch64_SysRegRead` that follows `AArch64_AutoGen_SysRegRead` is dead. -/

/-- With the debug state off, the model is not halted (the proof of `SeeRetryArms.halted_of_off'`, private there). -/
private theorem halted_of_off_dcc {s : State} (hoff : Debug.Off s) : Halted () s = .ok false s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  have hrun := Exception.halted_run s
  obtain ⟨u, hred, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  have hweq : w = Exception.edscrB s.regs :=
    (EStateM.Result.ok.inj (hred.symm.trans (Exception.edscr_read_run s))).1
  subst hweq
  have hhb : Exception.haltedB s.regs = false := by
    unfold Exception.haltedB
    rcases hst with h1 | h1 <;> simp [h1]
  rwa [hhb] at hrun

/-- `AArch64_SystemAccessTrap` on an EL0-reachable class ends in `ExceptionTaken`: any normal-end post
(the proof of `Dispatch.NoOk.g_systemAccessTrap_any`, whose module pulls in the read-selection decode chain). -/
private theorem g_systemAccessTrap_any_dcc {W : Footprint} {sX : State} {Is Iw : State → Prop} (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (target : BitVec 2) (ec : Int) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    G (ExecInvW W sX) Is Iw (ExcTakenDone W sX) (AArch64_SystemAccessTrap target ec) := fun u hu => by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hu).1).1
  have hT := hTarget u hu
  have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩ :=
    systemAccessTrap_call_from_s target ec u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hu) hEc hT
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 hu hel hEp hNoFar hRec hEdscr)

public section

/-- A non-modifying step whose value satisfies `P` at every strong state. -/
theorem g_bind_pred_dcc {W : Footprint} {sX : State} {Is Iw E : State → Prop} {α β : Type} {m : SailM α}
    {k : α → SailM β} (P : α → Prop) (hrun : ∀ s, ExecInvW W sX s → ∃ a, m s = .ok a s ∧ P a)
    (hk : ∀ a, P a → G (ExecInvW W sX) Is Iw E (k a)) : G (ExecInvW W sX) Is Iw E (m >>= k) := by
  intro s hs
  obtain ⟨a, hr, hp⟩ := hrun s hs
  have h := hk a hp s hs
  have e : (m >>= k) s = k a s := by simp only [bind, EStateM.bind, hr]
  rw [e]; exact h

theorem noOk_tdcc_DBGDTR_EL0_SysRegRead_part (b : Bool) {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hE : SimdAccess.el2At sX.regs = b) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673
  simp only [bind_assoc, pure_bind]
  refine g_bind_pred_dcc (fun p : ProcState => p.EL = EL0) (fun s hs => ⟨_, rfl, ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0⟩) (fun p hp => ?_)
  refine g_readMDSCR_tdcc_bind hD (fun _ hTd => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun h : Bool => h = false) (fun s hs => ⟨_, halted_of_off_dcc ((cycleExecReady_iff s).1 hs.1.1.1).1.off, rfl⟩) (fun _ hh => ?_)
  subst hh
  simp only [hp, hTd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  cases b
  all_goals (repeat' (first
    | (ev_head AArch64_SystemAccessTrap; refine g_systemAccessTrap_any_dcc hFp ha64 _ _ ?_ ?_ <;> first | decide | sys_trap_side)
    | sys_step))

theorem noOk_tdcc_DBGDTRRX_EL0_SysRegRead_part (b : Bool) {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hE : SimdAccess.el2At sX.regs = b) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf
  simp only [bind_assoc, pure_bind]
  refine g_bind_pred_dcc (fun p : ProcState => p.EL = EL0) (fun s hs => ⟨_, rfl, ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0⟩) (fun p hp => ?_)
  refine g_readMDSCR_tdcc_bind hD (fun _ hTd => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun _ : BitVec 64 => True) (fun s _ => ⟨_, rfl, trivial⟩) (fun _ _ => ?_)
  refine g_bind_pred_dcc (fun h : Bool => h = false) (fun s hs => ⟨_, halted_of_off_dcc ((cycleExecReady_iff s).1 hs.1.1.1).1.off, rfl⟩) (fun _ hh => ?_)
  subst hh
  simp only [hp, hTd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  cases b
  all_goals (repeat' (first
    | (ev_head AArch64_SystemAccessTrap; refine g_systemAccessTrap_any_dcc hFp ha64 _ _ ?_ ?_ <;> first | decide | sys_trap_side)
    | sys_step))

/-- **`DBGDTR_EL0` read at EL0 never returns normally** under `TdccOnAt` (D331). -/
theorem noOk_tdcc_DBGDTR_EL0_SysRegRead {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673 el op0 op1 CRn op2 CRm t) :=
  noOk_tdcc_DBGDTR_EL0_SysRegRead_part _ hFp ha64 hd hT hD el op0 op1 CRn op2 CRm t rfl

/-- **`DBGDTRRX_EL0` read at EL0 never returns normally** under `TdccOnAt` (D331). -/
theorem noOk_tdcc_DBGDTRRX_EL0_SysRegRead {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (_root_.ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf el op0 op1 CRn op2 CRm t) :=
  noOk_tdcc_DBGDTRRX_EL0_SysRegRead_part _ hFp ha64 hd hT hD el op0 op1 CRn op2 CRm t rfl

end

end IsaWitness.Std.Cycle.Proof.SysGen
