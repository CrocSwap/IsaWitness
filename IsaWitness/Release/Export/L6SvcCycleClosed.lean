/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ActualHostPC
public import IsaWitness.Release.Export.L6SvcNoSee
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # L6 Lane L5C (`#186` `SvcCycleLift`): Sail-closed SVC dispatch host PC + 4 and no-retry -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Host IsaWitness.Release.Export.L6Retry

namespace IsaWitness.Release.Export.L6SvcCycleClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- **D1210 `SvcCycleLift` (Row 186)**: an SVC word on actual dispatch through call and epilogue
gives projected `PC + 4` (`EntryHostPC s t`), completely closed down to Sail. -/
theorem entryHostPC_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc) (cfg : CfgScope s)
    (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    EntryHostPC s t :=
  entryHostPC_actual IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    start cfg scope hc

/-- An SVC cycle has no targetless SEE retry, completely closed down to Sail. -/
theorem svc_no_retry_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) : ¬ NoTargetRetryV2 real inv s t :=
  svc_no_retry start hw

end IsaWitness.Release.Export.L6SvcCycleClosed
end
