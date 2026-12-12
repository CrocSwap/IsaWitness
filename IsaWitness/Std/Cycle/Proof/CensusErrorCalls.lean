/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CensusWriteFp
public import IsaWitness.Std.Cycle.Proof.ReadPairContinuation
public import IsaWitness.Std.Cycle.Proof.MonitorErrorCalls
public import IsaWitness.Std.Cycle.Proof.ProfileErrorCalls
public import IsaWitness.Std.Cycle.Proof.PacErrorCalls
public import IsaWitness.Std.Cycle.Proof.DsbErrorCalls
public import IsaWitness.Std.Cycle.Proof.UndefinedErrorCalls
public import IsaWitness.Std.Cycle.Proof.TagErrorCalls
public import IsaWitness.Std.Cycle.Proof.WideErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.FaultCases
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3HypDefs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


variable {inv : InventoryWitnesses} {s sF r : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}

/-- Apply the projected call rules at the actual census footprint. Only
calls declared by the form can use its monitor, profile or PAC footprint. -/
theorem censusErrorCalls {ks : List CallKind} (d : DecodedForm inv)
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF r drawn w)
    (term : ∀ {α : Type}, Call α → Prop)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls)
    (out : ∀ k ∈ ks, k ∉ [CallKind.takeException, .sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls (censusWritesFp d.witness) ks r @term := by
  have ctx : GapCtx (censusWritesFp d.witness) r :=
    gapCtx_of_run H reach (censusWritesNC d.witness) d.witness.effects.calls
      (fun _ hl => censusWritesNC_gap hl)
  have fp := (S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved
    _ _ (H.invCanon _ _ d.inInv)).1
  obtain ⟨hw,dis⟩ := censusWriteFp d H.toS3HypBase
  have back := (reachExec_execInv H reach).2.1
  have mem := memPremises_reachExec H reach H.memCfg
  intro α a u hk hi hq
  have declared := sub _ hk
  have skip := out _ hk
  cases e : a.kind with
  | read | readP =>
    exact loadErrorCalls_of_gapCtx hw ctx @term a u (by rw [e]; simp) hi hq
  | write | writeP | writePO | atomic =>
    exact censusStoreAtomicErrorCalls d H.toS3HypBase ctx @term a u (by rw [e]; simp) hi hq
  | setExclusive =>
    rw [e] at declared
    exact monitorErrorCalls_of_census @term fp back mem declared a u (by rw [e]; simp) hi hq
  | exclusivePass =>
    exact passErrorCalls @term dis back mem a u (by rw [e]; simp) hi hq
  | profile =>
    rw [e] at declared
    exact profileErrorCalls_of_census @term fp declared a u (by rw [e]; simp) hi hq
  | pac =>
    rw [e] at declared
    have rc : Loc.field .RC ∈ censusWritesFp d.witness :=
      List.mem_insert_of_mem (List.mem_append_right _ (rc_mem_callWrites declared))
    exact pacErrorCalls ctx dis rc @term a u (by rw [e]; simp) hi hq
  | failDsbTransaction =>
    exact dsbErrorCalls ctx @term a u (by rw [e]; simp) hi hq
  | tagRead | tagWrite | atomicRCW | gcsPush | gcsPop | debug =>
    exact excludedErrorCalls _ _ @term a u (by rw [e]; simp) hi hq
  | load64B | store64B | store64BRet =>
    exact wideErrorCalls (ks := [a.kind]) d H.toS3HypBase reach @term
      (by simp [e]) (by simpa using declared) a u (by simp) hi hq
  | branchTargetException | barrier | barrierExt | query =>
    exact btiErrorCalls _ _ @term a u (by rw [e]; simp) hi hq
  | spAlignmentFault | alignmentAbort =>
    exact alignErrorCalls _ _ @term a u (by rw [e]; simp) hi hq
  | systemAccessTrap | fpAccessTrap =>
    exact accessErrorCalls _ _ @term a u (by rw [e]; simp) hi hq
  | undefinedFault | softwareBreakpoint =>
    exact undefinedErrorCalls _ _ @term a u (by rw [e]; simp) hi hq
  | defect δ =>
    cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc op => cases op <;> contradiction
    | defect op => exact (hq.scope : False).elim
    | _ => contradiction
  | _ => exact (skip (by rw [e]; simp)).elim

theorem nonDirect_subset {ks : List CallKind} :
    ∀ k ∈ nonDirect ks, k ∈ ks ∧ k ≠ CallKind.takeException := by
  intro k hk
  simpa [nonDirect] using hk

theorem censusErrorCalls_nonDirect (d : DecodedForm inv)
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF r drawn w)
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCalls (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) r @PartTakenTerm := by
  intro α a u hk hi hq
  refine censusErrorCalls (ks := nonDirect d.witness.effects.calls) d H reach @PartTakenTerm
    (fun k h => (nonDirect_subset k h).1) ?_ a u hk hi hq
  intro k h hit
  obtain ⟨mem,ne⟩ := nonDirect_subset k h
  exact (List.mem_cons.mp hit).elim ne (out k mem)

end
end IsaWitness.Std.Cycle.Proof
