/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CensusCycle
public import IsaWitness.Release.Export.L6SingleFaultOrder
public import IsaWitness.Release.Export.L6SimdSingleFault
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
open IsaWitness.Release.Export.L6SingleFaultOrder IsaWitness.Release.Export.L6SimdSingleFault
open IsaWitness.Cycle.Proof.L6.L2

def singleTable : List Form :=
  formsRegLoadStore ++ formsImmediate ++ formsSimdSingle

theorem singleKinds : ∀ f ∈ singleTable,
    ((fullInventory f).map fun w => w.effects.calls.all (memoryKinds.contains ·)) = some true := by
  decide +kernel

theorem singleOrders {op : Form} {wit : FormWitness op}
    (h : op ∈ singleTable) (canon : fullInventory op = some wit) :
    ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  simp only [singleTable, List.mem_append] at h
  rcases h with (reg | imm) | simd
  · exact (checkedSingleFaultOrder _ reg _ canon).2
  · exact (checkedImmediate _ imm _ canon).2
  · exact (checkedSimdSingleFault _ simd _ canon).2

theorem singleExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ singleTable) : L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have ks := singleKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have args := scope357 (real := real) start f x r dr w d cs reach form
  obtain ⟨order, arg⟩ := singleOrders h canon cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, ErrorOrder.quiet order safe,
      memoryCalls H reach form ks⟩)

end IsaWitness.Release.Export.L6Faults
