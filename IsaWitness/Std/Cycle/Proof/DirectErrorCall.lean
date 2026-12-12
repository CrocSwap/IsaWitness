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

-- CORE: recover the exact faulting PC for direct entries including extended access traps.
private theorem directEntry {W : Footprint} {r u before : State} {Is : State → Prop}
    (hi : ExecInvP W r u) {el : BitVec 2} {m : SailM Unit} {rec : ExceptionRecord}
    (target : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At u.regs = true) ∨
      (el = EL3 ∧ SimdAccess.hasEL3 u.regs = true))
    (same : Same u before) (live : EntryLivenessKindExt rec.exceptype) (np : rec.pavalid = false)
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
    live np
  have proj := (faultingPC_projection phase sync same lvl av on2 taken).2.2.2.1
  rw [route, taken]
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

/-- The explicit return argument matters even under a valid entry context. -/
@[expose] def FaultArg : ∀ {α : Type}, State → Call α → Prop
  | _, u, .exc (.takeException _ _ ret off) => ret = u.regs._PC ∧ off = 0
  | _, _, _ => True

-- CORE: distinguish the direct target, vector/AS0 EL3, and WFx/PAC EL3 routes.
theorem directErrorCall {W : Footprint} {r u : State} {Is : State → Prop}
    (hi : ExecInvP W r u) {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hq : ErrorCallQ u (.exc (.takeException el rec ret off)))
    (arg : FaultArg u (.exc (.takeException el rec ret off))) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r)
      ((Call.exc (.takeException el rec ret off)).run u) := by
  obtain ⟨rfl, rfl⟩ := arg
  have aux := directEntry (Is := Is) (m := AArch64_TakeException el rec u.regs._PC 0)
    (el := el) (rec := rec) (before := u) hi
  rcases hq.scope with h | h | h
  · exact aux (h.1.imp_right Or.inl) (same_refl' u) h.2.1 h.2.2.1 rfl
  · have h3 : SimdAccess.hasEL3 u.regs = true := by
      rcases h.2.1 with v | a
      · exact (Bool.and_eq_true_iff.mp v).1
      · have user := hi.1.1.1.1.1.user
        exact (SimdAccess.haveEL3_eq u.regs user.noAArch32Above).symm.trans (Bool.and_eq_true_iff.mp a).1
    exact aux (.inr (.inr ⟨h.1, h3⟩)) (same_refl' u) h.2.2.1 h.2.2.2.1 rfl
  · have h3 : SimdAccess.hasEL3 u.regs = true := h.2.1.elim (fun p => p.2.1) (fun p => p.2.1)
    exact aux (.inr (.inr ⟨h.1, h3⟩)) (same_refl' u) h.2.2.1 h.2.2.2.1 rfl

end
end IsaWitness.Std.Cycle.Proof

