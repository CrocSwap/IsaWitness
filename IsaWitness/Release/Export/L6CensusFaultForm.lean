/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CensusErrorCalls
import IsaWitness.ModelIface.Step.Export.L6PacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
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
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6FaultOrderProfile

theorem loadErrorCalls_of_gapCtx {W : Footprint} {r : State} (ctx : GapCtx fullInventory W r)
    (term : ∀ {α : Type}, Call α → Prop) : ErrorCalls @ErrorCallQ W [.read, .readP] r @term := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  intro α a u hk
  rcases List.mem_cons.mp hk with one | pair
  · exact L6ReadCalls.readErrorCalls back mem _ a u (List.mem_singleton.mpr one)
  exact L6ReadCalls.readPairErrorCalls back mem _ a u pair

def CensusFaultForm {g : Form} (wit : FormWitness g) : Prop :=
  (∀ k ∈ wit.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
    .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  ∀ cs ∈ wit.spec.cases, ∀ (R : Type) [SailReal R] y, FaultOrder (cs.prog R y)

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem CensusFaultForm.at_case (h : CensusFaultForm d.witness)
    (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    FaultCase real x r d cs := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have order := h.2 cs form.1 real d.fields
  exact ⟨(formGapCtx H reach form).2, order.2 _, ErrorOrder.quiet order.1 safe,
    censusErrorCalls_nonDirect H reach form h.1⟩

theorem CensusFaultForm.exit (h : CensusFaultForm d.witness)
    (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr (h.at_case H reach form))

end IsaWitness.Release.Export.L6Faults
