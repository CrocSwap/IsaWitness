/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Memory.Lanes.WaitProjection
public import IsaWitness.Release.Export.FaultVectorKit
public import IsaWitness.Release.Export.CheckedFpImm
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.Release.Export.InstructionFacts.FormsStepAll
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357.Kinds
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Immediate
public import IsaWitness.Release.Export.WordScope357
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultOrder nonDirect)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Release.Export.Host IsaWitness.Release.Export.SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa
namespace Wait

open IsaWitness.Forms.System.Missing11

theorem order (i : Bool) (rd : BitVec 5) : FaultOrder (timedWaitProg i rd) := by
  apply IsaWitness.Release.Export.Faults.FaultOrder.peek
  intro timeout
  have wait : FaultOrder (.call (fun _ => .userSys (.timedWait
      (if i then .interrupt timeout else .event timeout))) (fun _ => .done)) :=
    IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => IsaWitness.Release.Export.Faults.FaultOrder.done)
  refine IsaWitness.Release.Export.Faults.FaultOrder.closed.test (IsaWitness.Release.Export.Faults.FaultOrder.choice ?_) wait
  intro b
  cases b
  · exact wait
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail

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
      refine IsaWitness.Release.Export.Faults.FaultOrder.eodCases Wfet.body Wfet.form.seeIndex [] ?_
      exact fun b y => IsaWitness.Release.Export.Faults.FaultOrder.closed.test (IsaWitness.Release.Export.Faults.FaultOrder.eodW b (order false y.rd))
        (IsaWitness.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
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
      refine IsaWitness.Release.Export.Faults.FaultOrder.eodCases Wfit.body Wfit.form.seeIndex [] ?_
      exact fun b y => IsaWitness.Release.Export.Faults.FaultOrder.closed.test (IsaWitness.Release.Export.Faults.FaultOrder.eodW b (order true y.rd))
        (IsaWitness.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
    · contradiction

theorem calls {W : Footprint} (x : State)
    (dis : W.Pairwise Exception.Disj) (locs : ∀ l ∈ waitStateLocsTW, l ∈ W)
    (hd : Quiet W) :
    ErrorCalls @ErrorCallQ W [.branchTargetException,.timedWait] x @PartTakenTerm := by
  intro α a u hk hi q
  rcases List.mem_cons.mp hk with bti | htw
  · exact IsaWitness.Release.Export.Primitive.simpleCalls W x a u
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

end IsaWitness.Release.Export.Memory.Lanes
