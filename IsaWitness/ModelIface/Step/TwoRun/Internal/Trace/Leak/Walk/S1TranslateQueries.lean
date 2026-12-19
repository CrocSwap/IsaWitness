/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1WalkQueries
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.WalkState
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Start
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.MPAM
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option maxRecDepth 16000

@[expose] public section

#scoped_call_slice ArmFull.Functions.undefined_TLBLine
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.HaveTME
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.HaveSVE
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.SetInGuardedPage (b : Bool) :
    Checked (_root_.ArmFull.Functions.SetInGuardedPage b) := by
  unfold _root_.ArmFull.Functions.SetInGuardedPage
  constructor
  · intro s t v h
    simp only [ArmFull.writeReg, PreSail.writeReg] at h
    cases h
    exact ⟨[], by simp [AppendsEvents]⟩
  · intro s t u v a b' left right eq h₁ h₂ a₁ a₂ _
    simp only [ArmFull.writeReg, PreSail.writeReg] at h₁ h₂
    cases h₁; cases h₂
    have hl : left = [] := by
      have := a₁; simp only [AppendsEvents] at this
      exact List.append_right_eq_self.mp this.symm
    have hr : right = [] := by
      have := a₂; simp only [AppendsEvents] at this
      exact List.append_right_eq_self.mp this.symm
    subst hl; subst hr
    refine ⟨rfl, rfl, ⟨?_, eq.oracle, eq.occurrences⟩, fun _ same => same⟩
    exact congrArg (Register.InGuardedPage.set b) eq.regs

#scoped_call_slice ArmFull.Functions.S1TLBLookup
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1MinTxSZ
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_MaxTxSZ
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1TxSZFaults
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1ICacheEnabled
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.ConstrainUnpredictableBool
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingAccessFlagPermitted
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingDirtyStatePermitted
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1CheckPermissions
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.AArch64_S1DecodeTG0 (tg0 : BitVec 2) :
    Checked (_root_.ArmFull.Functions.AArch64_S1DecodeTG0 tg0) := by
  unfold _root_.ArmFull.Functions.AArch64_S1DecodeTG0
  simp only [ArmFull.Functions.__IMPDEF_bits, ArmFull.Functions.ImpDefBits, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_query_step
  all_goals
    exact checkedRegRead Register.__impdef_TG0
      (fun h => (congrArg Register.__impdef_TG0.get h).symm)

theorem C6WalkQueryLeaf.ArmFull.Functions.AArch64_S1DecodeTG1 (tg1 : BitVec 2) :
    Checked (_root_.ArmFull.Functions.AArch64_S1DecodeTG1 tg1) := by
  unfold _root_.ArmFull.Functions.AArch64_S1DecodeTG1
  simp only [ArmFull.Functions.__IMPDEF_bits, ArmFull.Functions.ImpDefBits, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_query_step
  all_goals
    exact checkedRegRead Register.__impdef_TG1
      (fun h => (congrArg Register.__impdef_TG1.get h).symm)

#scoped_call_slice ArmFull.Functions.AArch64_GetS1TTWParams
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 28 by walk_query_step
end
end
