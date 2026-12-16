/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Regime, Start Info, and Descriptor Queries

Replays `Leak/Walk/Start.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.TranslationRegime
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 10 by walk_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.start_translation (info : TranslationStartInfo) :
    WalkCongr (_root_.ArmFull.Functions.start_translation info) :=
  congrLogEvent (.translationStart info)

theorem WalkCongrLeaf.ArmFull.Functions.end_translation (desc : AddressDescriptor) :
    WalkCongr (_root_.ArmFull.Functions.end_translation desc) :=
  congrLogEvent (.translationEnd desc)

#scoped_call_slice ArmFull.Functions.AArch64_GetTranslationStartInfo
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 17 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_TTEntryAddress
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 10 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_DecodeDescriptorType
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_OAOutOfRange
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_congr_step
