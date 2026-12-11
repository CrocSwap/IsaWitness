/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Arch.SysTableFpModel
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import IsaWitness.Std.Kit.SysTableFpGate
import IsaWitness.Std.Kit.SysTableDispatch
import IsaWitness.Std.Arch.SysTableFp
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-!
# S3 Gap 12T: FP user system registers (`FPCR`, `FPSR`)

1. `fpGateAt_trap`: every trap the EL0 FP access gate selects has class 0 or 7 and targets EL1, EL2 (only with
   EL2 enabled) or EL3 (only when `fpTrap3`).
2. `pt_fpGateRaw`: the gate preserves `Pt` given `Pt` for the pass branch and the EL3 trap continuation.
   The EL3 branch is an explicit hypothesis in the shape of S3 Gap 3b (EL3 synchronous traps are allowed
   outcomes, `EL3TrapCall`).
3. `userSysRead_fpcr_pt`, `userSysRead_fpsr_pt`, `userSysWrite_fpcr_pt`, `userSysWrite_fpsr_pt`.
4. `s3_userSysFp_sat`: witness with every hypothesis discharged.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.SysTable

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

/-- The EL3 FP-trap continuation (S3 Gap 3b shape): the EL3 trap the gate selects only when `fpTrap3`. -/
def FpEl3Trap (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ u, ExecInvW W sX u → fpTrap3 u.regs = true →
    RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_SystemAccessTrap 3#2 7 u)

theorem fpGateAt_trap (r : Regs) (n : Nat) (el : BitVec 2) (ec : Int)
    (h : fpGateAt r = (n, .trap el ec)) :
    (ec = 0 ∨ ec = 7) ∧
      (el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At r = true) ∨ (el = 3#2 ∧ ec = 7 ∧ fpTrap3 r = true)) := by
  unfold fpGateAt at h
  unfold fpTrap1 fpTrap2a fpTrap2b fpTrap2c at h
  split at h
  · split at h <;> simp only [Prod.mk.injEq, FpGate.trap.injEq] at h <;> obtain ⟨-, rfl, rfl⟩ := h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨rfl, hc.1⟩)⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
  · split at h
    · simp only [Prod.mk.injEq, FpGate.trap.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
      rename_i h2
      simp only [Bool.and_eq_true] at h2
      exact ⟨Or.inr rfl, Or.inr (Or.inl ⟨rfl, h2.1.1⟩)⟩
    · split at h
      · simp only [Prod.mk.injEq, FpGate.trap.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
        rename_i h2
        simp only [Bool.and_eq_true] at h2
        exact ⟨Or.inr rfl, Or.inr (Or.inl ⟨rfl, h2.1.1⟩)⟩
      · split at h
        · simp only [Prod.mk.injEq, FpGate.trap.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
          rename_i h2
          simp only [Bool.and_eq_true] at h2
          exact ⟨Or.inr rfl, Or.inr (Or.inl ⟨rfl, h2.1.1⟩)⟩
        · split at h
          · rename_i h3
            split at h
            · simp at h
            · simp only [Prod.mk.injEq, FpGate.trap.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
              exact ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl, h3⟩)⟩
          · simp at h

theorem pt_fpGateRaw {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {pass : SailM Unit} (hPass : Pt W sX pass) (hEl3 : FpEl3Trap W sX) :
    Pt W sX (fpGateRaw pass) := by
  refine pt_iff.2 fun u hI => ?_
  have user := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
  rw [fpGateRaw_run u pass user.el0 user.noAArch32Above user.aa64el0]
  have hQ : ∀ n, ExecInvW W sX (fpQueryState u n) := fun n =>
    execInvW_same (skipState_same _ u).1 (skipState_same _ u).2.1 (skipState_same _ u).2.2 hI
  rcases hg : fpGateAt u.regs with ⟨n, gate⟩
  cases gate with
  | pass => exact pt_iff.1 hPass _ (hQ n)
  | undefined =>
      exact pt_iff.1 (pt_throw (α := Unit) (.Error_Undefined ()) (by decide)) _ (hQ n)
  | trap el ec =>
      obtain ⟨hEc, hEl⟩ := fpGateAt_trap u.regs n el ec hg
      rcases hEl with rfl | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩
      · exact runOK2_weaken (fun _ h => execW_of_execInvW h) _
          (systemAccessTrap_runOK2 hW ha64 (hQ n) 1#2 ec (hEc.elim Or.inl (fun h => Or.inr (Or.inl h)))
            (Or.inl rfl))
      · have user' := ((cycleExecReady_iff _).1 (hQ n).1.1.1).1.user
        have hEn : (Regime.el2Enabled (fpQueryState u n)).1 = true :=
          el2Enabled_of_el2At user' (by rw [fpQueryState_regs]; exact h2)
        exact runOK2_weaken (fun _ h => execW_of_execInvW h) _
          (systemAccessTrap_runOK2 hW ha64 (hQ n) 2#2 ec (hEc.elim Or.inl (fun h => Or.inr (Or.inl h)))
            (Or.inr ⟨rfl, hEn⟩))
      · exact hEl3 _ (hQ n) (by rw [fpQueryState_regs]; exact h3)

/-! ## `MRS Xt, FPCR` / `MRS Xt, FPSR` / `MSR FPCR, Xt` / `MSR FPSR, Xt` -/

/-- `MRS Xt, FPCR`: the EL0 FP access gate (trap to EL1/EL2, EL3 by `hEl3`, or Undefined), then the read. -/
theorem userSysRead_fpcr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hEl3 : FpEl3Trap W sX) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .fpcr t)).run := by
  refine pt_sysRegRead_of_autoGen .fpcr t ?_
  refine pt_iff.2 fun u hI => ?_
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 0#3 4#4 t.toNat u)
  rw [SysTable.Dispatch.fpcr_read, fpcrRead_gate EL0 t u hel0]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ hEl3) u hI
  exact pt_bind_ps_pt (ps_readReg Register.FPCR) fun v =>
    pt_bind_ps_pt (ps_iff.2 fun s hs => by rw [fpcr_get]; exact hs) fun w => pt_x_set64 W sX t w

/-- `MRS Xt, FPSR`: the EL0 FP access gate, then the read. -/
theorem userSysRead_fpsr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hEl3 : FpEl3Trap W sX) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .fpsr t)).run := by
  refine pt_sysRegRead_of_autoGen .fpsr t ?_
  refine pt_iff.2 fun u hI => ?_
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 1#3 4#4 t.toNat u)
  rw [SysTable.Dispatch.fpsr_read, fpsrRead_gate EL0 t u hel0]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ hEl3) u hI
  exact pt_bind_ps_pt (ps_readReg Register.FPSR) fun v => pt_x_set64 W sX t _

/-- `MSR FPCR, Xt`: the EL0 FP access gate, then the masked FPCR write. -/
theorem userSysWrite_fpcr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hEl3 : FpEl3Trap W sX) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .fpcr t)).run := by
  refine pt_sysRegWrite_of_autoGen .fpcr t ?_
  refine pt_iff.2 fun u hI => ?_
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 0#3 4#4 t.toNat u)
  rw [SysTable.Dispatch.fpcr_write, fpcrWrite_gate EL0 t u hel0]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ hEl3) u hI
  exact pt_bind_ps_pt (ps_x_read64 W sX t) fun v => pt_iff.2 fun w hIw => by
    rw [fpcr_set]
    exact execW_of_frames (.field .FPCR) (fpcrPut (Mk_FPCR_Type v)) (fpcrWriteRow.put_frames _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hIw.1.1

/-- `MSR FPSR, Xt`: the EL0 FP access gate, then the FPSR write. -/
theorem userSysWrite_fpsr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hEl3 : FpEl3Trap W sX) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .fpsr t)).run := by
  refine pt_sysRegWrite_of_autoGen .fpsr t ?_
  refine pt_iff.2 fun u hI => ?_
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 1#3 4#4 t.toNat u)
  rw [SysTable.Dispatch.fpsr_write, fpsrWrite_gate EL0 t u hel0]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ hEl3) u hI
  exact pt_bind_ps_pt (ps_x_read64 W sX t) fun v => pt_iff.2 fun w hIw => by
    simp only [PreSail.writeReg_apply]
    exact execW_of_frames (.field .FPSR) (fpsrPut (Mk_FPSR_Type v)) (fpsrWriteRow.put_frames _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hIw.1.1


/-! ## Non-vacuous witness -/

/-- On the pilot state `fpTrap3` is off and stays off along `ExecInvW [SEE]` (only SEE may differ), so the EL3
continuation holds; all four FP lemmas then run from the pilot with every hypothesis discharged. -/
theorem s3_userSysFp_sat :
    ∃ sX : IsaWitness.Std.State,
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX) ((Call.userSys (.read .fpcr 0#5)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX) ((Call.userSys (.read .fpsr 0#5)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX) ((Call.userSys (.write .fpcr 0#5)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX) ((Call.userSys (.write .fpsr 0#5)).run sX) := by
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
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hOff : fpTrap3 (witState witMemMapped).regs = false := by decide +kernel
  have hEl3 : FpEl3Trap [.bInt .SEE] (witState witMemMapped) := fun u hu h3 => by
    have hr : fpTrap3 u.regs = fpTrap3 (witState witMemMapped).regs := by
      rw [← hu.2]
      first
        | rfl
        | (simp only [Footprint.restore, List.foldl, Loc.copy]; rfl)
    rw [hr, hOff] at h3
    cases h3
  exact ⟨_, pt_iff.1 (userSysRead_fpcr_pt hW ha64 hEl3 0#5) _ hStart,
    pt_iff.1 (userSysRead_fpsr_pt hW ha64 hEl3 0#5) _ hStart,
    pt_iff.1 (userSysWrite_fpcr_pt hW ha64 hEl3 0#5) _ hStart,
    pt_iff.1 (userSysWrite_fpsr_pt hW ha64 hEl3 0#5) _ hStart⟩


end

end IsaWitness.Std.Cycle.Proof
