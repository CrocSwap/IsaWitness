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
public import IsaWitness.Std.Cycle.Proof.MonitorProjection
import all IsaWitness.Std.Cycle.Proof.S3GapExclusive
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem monitorErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) :
    ErrorCalls W [.setExclusive, .exclusivePass] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | setExclusive va size =>
      obtain ⟨_, n, c, rfl, bound, scope, memory, sec⟩ :=
        (memExclusiveArgs_gap va size dis back mem hi.1).1 mon hq.scope
      have h := setExclusive_projection dis mon hi scope memory sec bound
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | exclusivePass va size =>
      obtain ⟨n, c, rfl, bound, scope, memory, sec⟩ :=
        (memExclusiveArgs_gap va size dis back mem hi.1).2 hq.scope
      have h := exclusivePass_projection hi scope memory sec bound
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem passErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    :
    ErrorCalls W [.exclusivePass] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | exclusivePass va size =>
      obtain ⟨n, c, rfl, bound, scope, memory, sec⟩ :=
        (memExclusiveArgs_gap va size dis back mem hi.1).2 hq.scope
      have h := exclusivePass_projection hi scope memory sec bound
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem monitorErrorCalls_of_census {f : Form} {w : FormWitness f} {r : State}
    (term : ∀ {α : Type}, Call α → Prop) (fp : CensusFpOK w)
    (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (set : CallKind.setExclusive ∈ w.effects.calls) :
    ErrorCalls (censusWritesFp w) [.setExclusive, .exclusivePass] r @term :=
  monitorErrorCalls @term fp.2.2.2.1 back mem
    (List.mem_insert_of_mem (List.mem_append_right _ (monitor_mem_callWrites set)))

end
end IsaWitness.Std.Cycle.Proof
