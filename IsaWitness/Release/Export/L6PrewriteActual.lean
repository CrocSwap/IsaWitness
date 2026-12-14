/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6FullCensus
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.L6SystemCases IsaWitness.Release.L6.L5A
open IsaWitness.Release.Export.L6Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B

/-- The structural prewrite test only checks the program and its declared call kinds.
Both terminal and returning calls are handled by the concrete Sail suppliers. -/
theorem prewriteExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (order : FaultOrder (cs.prog real d.fields))
    (kinds : ∀ k ∈ nonDirect d.witness.effects.calls, k ∈ memoryKinds) :
    L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, order.2 _, ErrorOrder.quiet order.1 safe,
      nonDirectMemoryCalls H reach form kinds⟩)

def prewriteForms := staticForms ++ orderedExclusive ++ systemStatic ++ memoryTable

theorem prewrite_trap_actual (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (checked : d.form ∈ prewriteForms)
    (trap : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : CycleEpilogueReady t ∧ projRegs t = projRegs r := by
  simp only [prewriteForms, List.mem_append] at checked
  rcases checked with ((st | ord) | sys) | mem
  · exact (checkedPrewrite start reach form st t).2 trap nz
  · exact (orderedExit (l1CycleStart357S_toS3HypFullG start) reach form
      (scope357 (real := real) start f x r dr w d cs reach form) ord t).2 trap nz
  · exact (systemStaticExit start reach form sys t).2 trap nz
  · exact (memoryExit start reach form mem t).2 trap nz

end IsaWitness.Release.Export.L6Faults
