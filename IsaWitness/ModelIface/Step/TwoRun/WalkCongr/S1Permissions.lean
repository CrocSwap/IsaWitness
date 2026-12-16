/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1TranslateQueries
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Stage-1 Permissions & Granule Queries

Replays `AArch64_S1CheckPermissions` and `AArch64_S1DecodeTG0/1` under `WalkCongr`
(split out for C4 <= 60s A725 module time).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000

#scoped_call_slice ArmFull.Functions.AArch64_S1CheckPermissions
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.AArch64_S1DecodeTG0 (tg0 : BitVec 2) :
    WalkCongr (_root_.ArmFull.Functions.AArch64_S1DecodeTG0 tg0) := by
  unfold _root_.ArmFull.Functions.AArch64_S1DecodeTG0
  simp only [ArmFull.Functions.__IMPDEF_bits, ArmFull.Functions.ImpDefBits, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.AArch64_S1DecodeTG1 (tg1 : BitVec 2) :
    WalkCongr (_root_.ArmFull.Functions.AArch64_S1DecodeTG1 tg1) := by
  unfold _root_.ArmFull.Functions.AArch64_S1DecodeTG1
  simp only [ArmFull.Functions.__IMPDEF_bits, ArmFull.Functions.ImpDefBits, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_congr_step
