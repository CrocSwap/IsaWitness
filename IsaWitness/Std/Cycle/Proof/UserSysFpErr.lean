/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.UserSysReadErr
public import IsaWitness.Std.Cycle.Proof.AccessErrorCalls
public import IsaWitness.Std.Arch.SysTableFpModel
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Kit.SysTableFpGate
import IsaWitness.Std.Kit.SysTableDispatch
import IsaWitness.Std.Arch.SysTableFp
import all IsaWitness.Std.Arch.SysTableFpModel.Defs
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# Error calls of the EL0 FP register accesses (burn-5, pipeline A40 system ErrorCalls)

The FP access gate (`fpGateRaw`) passes, raises Undefined, or traps to EL1, to EL2 (when EL2 is enabled), or to
EL3 (class 7, only when `fpTrap3`). `tok_sysTrap3` is the EL3 leaf from an `ExecW` state (the `accessEntry` shape
of `AccessErrorCalls`, with `ExecW` for `ExecInvP`); `tok_fpGateRaw` keeps `Tok` through the gate.
-/

open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.SysTable

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem tok_sysTrap3 {r u : State} (hw : ExecW r u) (hp : projRegs u = projRegs r)
    (tfp : SysTable.fpTrap3 u.regs = true) :
    RunOK2 (ExecW r) (fun t => projRegs t = projRegs r) (TakenRegs r) (AArch64_SystemAccessTrap EL3 7 u) := by
  have user := hw.1.1.user
  have h3 : SimdAccess.hasEL3 u.regs = true := (Bool.and_eq_true_iff.mp tfp).1
  have av3 := (SimdAccess.haveEL3_eq u.regs user.noAArch32Above).trans h3
  obtain ⟨_, before, ⟨rec, kind, np, rfl⟩, same, route⟩ := systemTrapClasses_handoff EL3 7 u
    user.el0 (by decide) av3 user.aarch64 user.aa64el0 (.inr (.inl rfl))
  have live : EntryLivenessKind rec.exceptype := by
    rcases kind with e | e | e <;> rw [e] <;> exact (entryLivenessKind_iff _).2 (by simp)
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 hw
  have lvl : EL3 = EL1 ∨ EL3 = EL2 ∨ EL3 = EL3 := .inr (.inr rfl)
  have on2 : EL3 = EL2 → (el2Enabled u).1 = true := by intro e; cases e
  obtain ⟨out, taken, ep, _⟩ := takeException_taken_any EL3 lvl rec u.regs._PC 0 u before
    phase sync (by rw [thisInstrA64_iff.1 enc]; intro e; cases e) same av3 on2
    ((entryLivenessKindExt_iff _).2 (.inl live)) np
  have proj := (faultingPC_projection phase sync same lvl av3 on2 taken).2.2.2.1
  rw [route, taken]
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans hp⟩⟩

theorem tok_fpGateRaw {r : State} {pass : SailM Unit} (hPass : Tok r pass) : Tok r (fpGateRaw pass) := by
  intro u hu hp
  have user := ((cycleExecReady_iff u).1 hu.1).1.user
  rw [fpGateRaw_run u pass user.el0 user.noAArch32Above user.aa64el0]
  rcases hg : fpGateAt u.regs with ⟨n, gate⟩
  have hq : ExecW r (fpQueryState u n) :=
    execW_same (skipState_same _ u).1 (skipState_same _ u).2.1 (skipState_same _ u).2.2.1 hu
  have hpq : projRegs (fpQueryState u n) = projRegs r :=
    (projRegs_congr (fpQueryState_regs u n)).trans hp
  cases gate with
  | pass => exact hPass _ hq hpq
  | undefined =>
      exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; rfl,
        by simp only [IsExceptionTaken, Bool.false_eq_true, ite_false]; exact hpq⟩
  | trap el ec =>
      obtain ⟨hEc, hEl⟩ := fpGateAt_trap u.regs n el ec hg
      rcases hEl with rfl | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩
      · exact sysAccess_runOK2 hq hpq (Or.inl rfl) (hEc.elim Or.inl (fun h => Or.inr (Or.inl h)))
      · have user' := ((cycleExecReady_iff _).1 hq.1).1.user
        have hEn : (Regime.el2Enabled (fpQueryState u n)).1 = true :=
          el2Enabled_of_el2At user' (by rw [fpQueryState_regs]; exact h2)
        exact sysAccess_runOK2 hq hpq (Or.inr ⟨rfl, hEn⟩) (hEc.elim Or.inl (fun h => Or.inr (Or.inl h)))
      · exact tok_sysTrap3 hq hpq (by rw [fpQueryState_regs]; exact h3)

theorem tok_of_tw {r : State} {α : Type} {m : SailM α} (h : Tw r m) : Tok r m := fun v hv _ => by
  obtain ⟨a, w, e, hw⟩ := h v hv
  rw [e]; exact hw

theorem tok_fpcr_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 0#3 4#4 t.toNat) := by
  intro u hu hp
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  rw [SysTable.Dispatch.fpcr_read, fpcrRead_gate EL0 t u hel0]
  refine tok_fpGateRaw (tok_of_tw ?_) u hu hp
  exact tw_bind (tw_readReg _) fun v => tw_bind (fun s hs => ⟨_, s, fpcr_get v s, hs⟩) fun w => tw_xset t w

theorem tok_fpsr_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 1#3 4#4 t.toNat) := by
  intro u hu hp
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  rw [SysTable.Dispatch.fpsr_read, fpsrRead_gate EL0 t u hel0]
  exact tok_fpGateRaw (tok_of_tw (tw_bind (tw_readReg _) fun v => tw_xset t _)) u hu hp

/-- Every EL0 register read (`MRS Xt, <reg>`) meets the terminal error obligation. -/
theorem userSysRead_errorOK {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.read reg t)).run u) := by
  cases reg with
  | tpidr_el0 => exact read_errorOK_of_auto .tpidr_el0 t (by decide) (tok_tpidr_auto t) hi
  | tpidrro_el0 => exact read_errorOK_of_auto .tpidrro_el0 t (by decide) (tok_tpidrro_auto t) hi
  | nzcv => exact read_errorOK_of_auto .nzcv t (by decide) (tok_nzcv_auto t) hi
  | fpcr => exact read_errorOK_of_auto .fpcr t (by decide) (tok_fpcr_auto t) hi
  | fpsr => exact read_errorOK_of_auto .fpsr t (by decide) (tok_fpsr_auto t) hi
  | dczid_el0 => exact read_dczid_errorOK t hi

end
end IsaWitness.Std.Cycle.Proof
