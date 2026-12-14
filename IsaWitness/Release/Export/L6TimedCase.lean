/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5A.WaitProjection
public import IsaWitness.Release.Export.L6FaultVectorKit
public import IsaWitness.Release.Export.L6CheckedFpImm
public import IsaWitness.Release.Export.L6WordScope357
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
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
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6.L5B (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.L6.L1
open IsaWitness.Release.Export.L6Host IsaWitness.Release.Export.L6SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa
namespace Wait


open IsaWitness.Forms.System.Missing11

theorem order (i : Bool) (rd : BitVec 5) : FaultOrder (timedWaitProg i rd) := by
  apply FaultOrder.peek
  intro timeout
  have wait : FaultOrder (.call (fun _ => .userSys (.timedWait
      (if i then .interrupt timeout else .event timeout))) (fun _ => .done)) :=
    FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => FaultOrder.done)
  refine FaultOrder.closed.test (FaultOrder.choice ?_) wait
  intro b
  cases b
  · exact wait
  · exact FaultOrder.fail

def Checked {op : Form} (wit : FormWitness op) : Prop :=
  wit.effects.calls = [.branchTargetException,.timedWait] ∧
  (∀ l ∈ waitStateLocsTW, l ∈ censusWritesFp wit) ∧ Quiet (censusWritesFp wit) ∧
  ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] y, FaultOrder (cs.prog real y)

theorem checked {op : Form} (h : op ∈ systemTimedWait)
    {wit : FormWitness op} (canon : fullInventory op = some wit) : Checked wit := by
  simp only [systemTimedWait,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · have table : fullInstance.data Wfet.form = some Wfet.data := rfl
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at canon
    split at canon
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans table)
      cases Option.some.inj canon
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change ∀ l ∈ waitStateLocsTW, l ∈ Loc.bInt .SEE :: waitStateLocsTW
        exact fun l hl => List.mem_cons_of_mem _ hl
      · change Quiet (Loc.bInt .SEE :: waitStateLocsTW)
        unfold Quiet
        decide +kernel
      refine FaultOrder.eodCases Wfet.body Wfet.form.seeIndex [] ?_
      exact fun b y => FaultOrder.closed.test (FaultOrder.eodW b (order false y.rd))
        (FaultOrder.eodW b FaultOrder.fail)
    · contradiction
  · have table : fullInstance.data Wfit.form = some Wfit.data := rfl
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at canon
    split at canon
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans table)
      cases Option.some.inj canon
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change ∀ l ∈ waitStateLocsTW, l ∈ Loc.bInt .SEE :: waitStateLocsTW
        exact fun l hl => List.mem_cons_of_mem _ hl
      · change Quiet (Loc.bInt .SEE :: waitStateLocsTW)
        unfold Quiet
        decide +kernel
      refine FaultOrder.eodCases Wfit.body Wfit.form.seeIndex [] ?_
      exact fun b y => FaultOrder.closed.test (FaultOrder.eodW b (order true y.rd))
        (FaultOrder.eodW b FaultOrder.fail)
    · contradiction

theorem calls {W : Footprint} (x : State)
    (dis : W.Pairwise Exception.Disj) (locs : ∀ l ∈ waitStateLocsTW, l ∈ W)
    (hd : Quiet W) :
    ErrorCalls @ErrorCallQ W [.branchTargetException,.timedWait] x @PartTakenTerm := by
  intro α a u hk hi q
  rcases List.mem_cons.mp hk with bti | htw
  · exact IsaWitness.Release.Export.L6Primitive.simpleCalls W x a u
      (List.mem_cons.mpr (.inl bti)) hi q
  have eq := List.mem_singleton.mp htw
  cases a with
  | userSys op =>
    cases op with
    | timedWait tw => exact ⟨fun _ => timed dis locs hd hi tw, fun h => False.elim h⟩
    | _ => contradiction
  | mem op => cases op <;> contradiction
  | sys op => cases op <;> contradiction
  | exc op => cases op <;> contradiction
  | _ => contradiction

end Wait


variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem timedCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemTimedWait) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have dis := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1.2.2.2.1
  have args := scope357 (real := real) start f x r dr w d cs reach form
  obtain ⟨ks,locs,quiet,orders⟩ := Wait.checked h (H.invCanon _ _ d.inInv)
  obtain ⟨order,arg⟩ := orders cs form.1 real d.fields
  have ok : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm := by
    rw [ks]
    exact Wait.calls x dis locs quiet
  have ex := exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, ErrorOrder.quiet order safe, ok⟩)
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ep,proj⟩ := (ex u).2 run nz
  exact ⟨ep,.inl proj⟩

end IsaWitness.Release.L6.L5A
