/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.SysAccessProjection
import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Arch.SysTableFpModel.Defs
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

private theorem accessEntry {W : Footprint} {r u before : State} {Is : State → Prop}
    (hi : ExecInvP W r u) {el : BitVec 2} {m : SailM Unit} {rec : ExceptionRecord}
    (target : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At u.regs = true) ∨
      (el = EL3 ∧ SimdAccess.hasEL3 u.regs = true))
    (same : Same u before) (live : EntryLivenessKind rec.exceptype) (np : rec.pavalid = false)
    (route : m u = AArch64_TakeException el rec u.regs._PC 0 before) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r) (m u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 hw
  have user := hw.1.1.user
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := target.imp_right (Or.imp And.left And.left)
  have av : haveEL u.regs el = true := by
    rcases target with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rfl
    · exact el2Enabled_haveEL u (el2Enabled_of_el2At user h)
    · exact (SimdAccess.haveEL3_eq u.regs user.noAArch32Above).trans h
  have on2 : el = EL2 → (el2Enabled u).1 = true := by
    rcases target with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · intro e; cases e
    · exact fun _ => el2Enabled_of_el2At user h
    · intro e; cases e
  obtain ⟨out, taken, ep, _⟩ := takeException_taken_any el lvl rec u.regs._PC 0 u before
    phase sync (by rw [thisInstrA64_iff.1 enc]; intro e; cases e) same av on2
    ((entryLivenessKindExt_iff _).2 (.inl live)) np
  have proj := (faultingPC_projection phase sync same lvl av on2 taken).2.2.2.1
  rw [route, taken]
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem fpAccess_projection {W : Footprint} {r u : State} {Is : State → Prop}
    (hi : ExecInvP W r u) {el : BitVec 2} (hq : ErrorCallQ u (.exc (.fpAccessTrap el))) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r) ((Call.exc (.fpAccessTrap el)).run u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  obtain ⟨_, before, ⟨rec, dest, branch, _, np, rfl⟩, same, route⟩ :=
    fpAccessTrap_handoff el u (execConfig_of_ready hw.1 hw.2.1.1)
  refine accessEntry (m := AArch64_AdvSIMDFPAccessTrap el) hi (el := dest) ?_ same ?_ np route
  · rcases branch with ⟨e, at2, _⟩ | ⟨rfl, _⟩
    · exact .inr (.inl ⟨e, at2⟩)
    · rcases hq.scope with h | h | h
      · exact Or.imp_right Or.inl h
      · exact .inr (.inr ⟨h.1, (Bool.and_eq_true_iff.mp h.2).1⟩)
      · exact False.elim h
  · rcases branch with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact (entryLivenessKind_iff _).2 (by simp)

theorem systemAccess_projection {W : Footprint} {r u : State} {Is : State → Prop}
    (hi : ExecInvP W r u) {el : BitVec 2} {ec : Int} (hq : ErrorCallQ u (.exc (.systemAccessTrap el ec))) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r) ((Call.exc (.systemAccessTrap el ec)).run u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  have user := hw.1.1.user
  rcases hq.scope with h | h | h
  · exact sysAccess_call_runOK2 hw (projRegs_of_execInvP hi)
      (Or.imp_right (fun p => ⟨p.1, el2Enabled_of_el2At user p.2⟩) h.2) h.1
  · exact False.elim h
  · change el = 3#2 ∧ ec = 7 ∧ SysTable.fpTrap3 u.regs = true at h
    obtain ⟨rfl, rfl, tfp⟩ := h
    have h3 : SimdAccess.hasEL3 u.regs = true := (Bool.and_eq_true_iff.mp tfp).1
    have av := (SimdAccess.haveEL3_eq u.regs user.noAArch32Above).trans h3
    obtain ⟨_, before, ⟨rec, kind, np, rfl⟩, same, route⟩ := systemTrapClasses_handoff EL3 7 u
      user.el0 (by decide) av user.aarch64 user.aa64el0 (.inr (.inl rfl))
    refine accessEntry (m := AArch64_SystemAccessTrap EL3 7) hi (el := EL3)
      (.inr (.inr ⟨rfl, h3⟩)) same ?_ np route
    rcases kind with e | e | e <;> rw [e] <;> exact (entryLivenessKind_iff _).2 (by simp)

theorem accessErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.fpAccessTrap, .systemAccessTrap] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e =>
    cases e with
    | fpAccessTrap el =>
      exact ⟨fun _ => fpAccess_projection hi hq, fun _ => fpAccess_projection hi hq⟩
    | systemAccessTrap el ec =>
      exact ⟨fun _ => systemAccess_projection hi hq, fun _ => systemAccess_projection hi hq⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
