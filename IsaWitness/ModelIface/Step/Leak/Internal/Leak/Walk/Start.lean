/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph

/-! Paired regime selection, start information, and descriptor queries. -/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

#scoped_call_slice ArmFull.Functions.TranslationRegime
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 10 by walk_query_step

end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

theorem C6WalkQueryLeaf.ArmFull.Functions.start_translation (info : TranslationStartInfo) :
    Checked (_root_.ArmFull.Functions.start_translation info) := pairedLog (.translationStart info)

theorem C6WalkQueryLeaf.ArmFull.Functions.end_translation (desc : AddressDescriptor) :
    Checked (_root_.ArmFull.Functions.end_translation desc) := pairedLog (.translationEnd desc)

#scoped_call_slice ArmFull.Functions.AArch64_GetTranslationStartInfo
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 17 by walk_query_step

end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

#scoped_call_slice ArmFull.Functions.AArch64_TTEntryAddress
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 10 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_DecodeDescriptorType
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining []
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_OAOutOfRange
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining []
  take 12 by walk_query_step
end
end
