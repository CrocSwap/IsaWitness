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
import IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable
import IsaWitness.Std.Cycle.Proof.S3GcsUnreachable
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The call scope excludes RCW and tag operations. Execution readiness
also rules out GCS pushes and pops and both debug calls. -/
theorem excludedErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | tagRead _ _ | tagWrite _ _ _ | atomicRCW _ _ _ _ => exact (hq.scope : False).elim
    | gcsPush v =>
      have h : Forms.Branch.gcsPushAt u.regs = true := hq.scope
      rw [gcsPushAt_false_of_execInvW hi.1] at h
      cases h
    | gcsPop v k =>
      have h : Forms.Branch.gcsPushAt u.regs = true := hq.scope
      rw [gcsPushAt_false_of_execInvW hi.1] at h
      cases h
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | debug op =>
    have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
    have ready := ((cycleExecReady_iff u).1 (execW_iff.1 hw).1).1
    cases op with
    | changeState t =>
      have h : haltedAt u.regs = true := hq.scope
      rw [haltedAt_false_of_stepReady ready] at h
      cases h
    | haltInstruction =>
      have h : Forms.System.HaltControl.hde u.regs = true := hq.scope
      rw [hde_false_of_stepReady ready] at h
      cases h
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem tagErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.tagRead, .tagWrite] r @term :=
  ErrorCalls.subset (ks := [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug])
    (excludedErrorCalls W r @term) (by simp)

theorem debugErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.debug] r @term :=
  ErrorCalls.subset (ks := [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug])
    (excludedErrorCalls W r @term) (by simp)

theorem gcsErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.gcsPush, .gcsPop] r @term :=
  ErrorCalls.subset (ks := [.tagRead, .tagWrite, .atomicRCW, .gcsPush, .gcsPop, .debug])
    (excludedErrorCalls W r @term) (by simp)

end
end IsaWitness.Std.Cycle.Proof
