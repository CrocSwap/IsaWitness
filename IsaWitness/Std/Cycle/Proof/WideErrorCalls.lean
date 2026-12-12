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
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3HypDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


/-- LS64 calls in the actual form census are incompatible with their dynamic scope.
The feature bits agree through fetch, any SEE retry, and earlier form steps. -/
theorem wideErrorCalls {inv : InventoryWitnesses} {s sF r : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {W : Footprint} {ks : List CallKind} (d : DecodedForm inv)
    (H : S3HypBase inv s c acc) (reach : ReachExec s sF r drawn w)
    (term : ∀ {α : Type}, Call α → Prop)
    (wide : ∀ k ∈ ks, k ∈ [CallKind.load64B, .store64B, .store64BRet])
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls) : ErrorCalls W ks r @term := by
  intro α a u hk hi hq
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have hw := wide _ hk
  have hm := cen.2.2.2.2 _ hw (sub _ hk)
  have fix := (reachExec_execInv_base H reach).2.2
  have feat : ∀ f, featureAt u.regs f = featureAt s.regs f := fun f =>
    (execInvW_featureAt_eq hi.1 f).trans (by simp only [featureAt, fix])
  suffices ls : featureAt s.regs .FEAT_LS64 = true by
    have out := H.ls64Out ls d.form hm
    rw [d.inInv] at out
    cases out
  cases a with
  | mem op =>
    cases op with
    | load64B _ _ | store64B _ _ _ => rw [← feat]; exact hq.scope
    | store64BRet _ _ _ =>
      apply H.ls64Dep
      rw [← feat, ← feat .FEAT_LS64_ACCDATA]
      exact hq.scope
    | _ => simp [Call.kind, Mem.Call.kind] at hw
  | sys op => cases op <;> simp [Call.kind] at hw
  | userSys op => cases op <;> simp [Call.kind] at hw
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hw
  | _ => simp [Call.kind] at hw

end
end IsaWitness.Std.Cycle.Proof
