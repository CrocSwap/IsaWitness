/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W2 — Oracle & Security Query Leaves

Replays `Leak/Walk/Oracle.lean` `#scoped_call_slice` leaves under `WalkCongr`
(`NoFault__1`, `undefined_AddressDescriptor`, `undefined_S1TTWParams`, `IsFeatureImplemented`,
`SecurityStateAtEL`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.NoFault__1
  using WalkCongr as WalkCongrOracleLeaf reusing []
  inlining []
  take 19 by walk_oracle_congr_step

#scoped_call_slice ArmFull.Functions.undefined_AddressDescriptor
  using WalkCongr as WalkCongrOracleLeaf reusing []
  inlining []
  take 30 by walk_oracle_congr_step

#scoped_call_slice ArmFull.Functions.undefined_S1TTWParams
  using WalkCongr as WalkCongrOracleLeaf reusing []
  inlining []
  take 25 by walk_oracle_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    WalkCongr (IsFeatureImplemented f) := congrFeature f

#scoped_call_slice ArmFull.Functions.SecurityStateAtEL
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 19 by walk_congr_step


