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
import all IsaWitness.Std.Cycle.Proof.AccessErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import all IsaWitness.Std.Model.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem undefinedCall_projection {W : Footprint} {r u : State} {Is : State → Prop}
    (hi : ExecInvP W r u) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r) ((Call.exc .undefinedFault).run u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  have user := hw.1.1.user
  obtain ⟨before, rec, same, kind, np, route⟩ := undef_handoff_pavalid u user.el0
  refine accessEntry (m := AArch64_UndefinedFault ()) hi (rec := rec)
    (el := undefTarget (el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27)) ?_ same ?_ np route
  · rw [undefTarget_eq]
    split
    · rename_i h
      have h1 := IsaWitness.Std.Mem.el2_run u.regs user.noAArch32Above user.aa64el0 u rfl
      have h2 := el2Enabled_run u
      rw [h1] at h2
      injection h2 with e _
      exact .inr (.inl ⟨rfl, e.trans (Bool.and_eq_true_iff.mp h).1⟩)
    · exact .inl rfl
  · rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)

theorem breakpointCall_projection {W : Footprint} {r u : State} {Is : State → Prop}
    (hi : ExecInvP W r u) (imm : BitVec 16) :
    RunOK2 Is (fun t => projRegs t = projRegs r) (TakenRegs r) ((Call.exc (.softwareBreakpoint imm)).run u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  obtain ⟨_, before, ⟨rec, kind, _, np, rfl⟩, same, route⟩ :=
    softwareBreakpoint_handoff imm u (execConfig_of_ready hw.1 hw.2.1.1)
  refine accessEntry (m := AArch64_SoftwareBreakpoint imm) hi (rec := rec)
    (el := breakpointTarget u.regs) ?_ same ?_ np route
  · unfold breakpointTarget
    split
    · rename_i h
      exact .inr (.inl ⟨rfl, (Bool.and_eq_true_iff.mp h).1⟩)
    · exact .inl rfl
  · rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)

theorem undefinedErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.undefinedFault, .softwareBreakpoint] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e =>
    cases e with
    | undefinedFault =>
      exact ⟨fun _ => undefinedCall_projection hi, fun _ => undefinedCall_projection hi⟩
    | softwareBreakpoint imm =>
      exact ⟨fun _ => breakpointCall_projection hi imm, fun _ => breakpointCall_projection hi imm⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
