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
public import IsaWitness.Std.Cycle.Proof.S3ProfileStrong
public import IsaWitness.Std.Cycle.Proof.QueryProjection
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

private theorem userAmbient : ∀ k ∈ userLocs, ∀ l ∈ CycleAmbient, LocAlg.overlap k l = false := by
  unfold userLocs CycleAmbient
  decide

theorem execInvP_profile {W : Footprint} {r u : State} (dis : W.Pairwise Exception.Disj)
    (ambient : ∀ l ∈ CycleAmbient.tail, l ∈ W) (hi : ExecInvP W r u) (op : ProfOp) :
    ∃ t, (Call.profile op).run u = .ok () t ∧ ExecInvP W r t := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  obtain ⟨t, hrun, _, _, _, _, rest⟩ := Debug.Off.profileOff u op hw.1.1.off hw.1.1.user
  have strong := profile_runOK2_strong dis hi.1 ambient op
  change (Call.profile op).run u = .ok () t at hrun
  rw [hrun] at strong
  refine ⟨t, hrun, strong, fun k hk => LocAlg.agreeAt_trans (hi.2 k hk) (LocAlg.agreeAt_symm ?_)⟩
  unfold LocAlg.AgreeAt
  calc k.copy t.regs u.regs = k.copy t.regs (Footprint.restore CycleAmbient u.regs t.regs) := by rw [rest]
    _ = Footprint.restore CycleAmbient u.regs (k.copy t.regs t.regs) :=
      LocAlg.copy_restore_comm (userAmbient k hk) _ _ _
    _ = u.regs := by rw [LocAlg.copy_self, rest]

theorem profileErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (ambient : ∀ l ∈ CycleAmbient.tail, l ∈ W) :
    ErrorCalls W [.profile] r @term := by
  intro α a u hk hi _
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | profile op =>
    obtain ⟨t, hrun, post⟩ := execInvP_profile dis ambient hi op
    rw [hrun]
    exact ⟨fun _ => post, fun _ => trivial⟩
  | _ => simp [Call.kind] at hk

theorem profileErrorCalls_of_census {f : Form} {w : FormWitness f} {r : State}
    (term : ∀ {α : Type}, Call α → Prop) (fp : CensusFpOK w) (op : CallKind.profile ∈ w.effects.calls) :
    ErrorCalls (censusWritesFp w) [.profile] r @term :=
  profileErrorCalls @term fp.2.2.2.1 (fun _ hl =>
    List.mem_insert_of_mem (List.mem_append_right _ (profile_mem_callWrites op hl)))

end
end IsaWitness.Std.Cycle.Proof
