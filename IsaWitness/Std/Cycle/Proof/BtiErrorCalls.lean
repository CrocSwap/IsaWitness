/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ErrorCensus
public import IsaWitness.Std.Cycle.Proof.BarrierProjection
public import IsaWitness.Std.Cycle.Proof.BtiCallProjection
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem ErrorCallQ.scope {α : Type} {a : Call α} {u : State} (h : ErrorCallQ u a) :
    WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u a :=
  h.2 (noDefect_of_callScope u a h.1.1.1)

variable {W : Footprint} {r : State} {ks ls : List CallKind} {term : ∀ {α : Type}, Call α → Prop}

theorem ErrorCalls.subset (h : ErrorCalls W ks r @term) (sub : ∀ k ∈ ls, k ∈ ks) :
    ErrorCalls W ls r @term :=
  fun a u hk hi hq => h a u (sub _ hk) hi hq

theorem ErrorCalls.append (h : ErrorCalls W ks r @term) (g : ErrorCalls W ls r @term) :
    ErrorCalls W (ks ++ ls) r @term := by
  intro α a u hk hi hq
  rcases List.mem_append.mp hk with hk | hk
  · exact h a u hk hi hq
  · exact g a u hk hi hq

/-- BTI faults and pure barriers and queries are safe at every footprint,
regardless of which of them the form treats as terminal. -/
theorem btiErrorCalls (W : Footprint) (r : State) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.branchTargetException, .barrier, .barrierExt, .query] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | barrier b =>
    have h := barrier_projection (E := TakenRegs r) hi b
    exact ⟨fun _ => h.1, fun _ => h.2⟩
  | barrierExt b =>
    have h := barrierExt_projection (E := TakenRegs r) hi b
    exact ⟨fun _ => h.1, fun _ => h.2⟩
  | query q =>
    have pre : LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs := hq.scope
    obtain ⟨v, t, hr, hs, hm, ht, _⟩ := q.declared.1 u (pre (bigEndPre_of_execInvW hi.1))
    simp only [Call.run, hr, RunOK2]
    exact ⟨fun _ => execInvP_same hs hm ht hi, fun _ => trivial⟩
  | exc e =>
    cases e with
    | branchTargetException va =>
      exact ⟨fun _ => btiCall_projection hi va, fun _ => btiCall_projection hi va⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof

