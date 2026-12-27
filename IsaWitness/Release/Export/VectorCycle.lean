/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.ClassCycle
public import IsaWitness.Release.Export.AccessActual
public import IsaWitness.Release.Export.CheckedSaturating0
public import IsaWitness.Release.Export.CheckedSaturating1
public import IsaWitness.Release.Export.CheckedSaturating2
public import IsaWitness.Release.Export.CheckedSaturating3
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Access (CheckedAccess)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

open IsaWitness.Release.Export.Memory.Lanes IsaWitness.Release.Export.UserAccess IsaWitness.Release.Export.Access

def vectorForms : List Form :=
  formsFpFamilies ++ formsSaturating0 ++ formsSaturating1 ++ formsSaturating2 ++ formsSaturating3

theorem checkedVector : CheckedAccess vectorForms :=
  (((checkedFpFamilies_actual.append (checkedSaturating0 trapProjection)).append
    (checkedSaturating1 trapProjection)).append (checkedSaturating2 trapProjection)).append
      (checkedSaturating3 trapProjection)

theorem vector_nonSvc : Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∉ vectorForms := by
  decide +kernel

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- The residual identifies an executed form outside the static and FP tables, including
on a SEE retry. In particular the first classification is not used as a proxy. -/
def OutsideFP (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∃ f x dr w r, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧
    d.form ∉ staticForms ∧ d.form ∉ vectorForms

end IsaWitness.Release.Export.Faults
