/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.BranchFaultForm
public import IsaWitness.Std.Cycle.Proof.SystemTable
public import IsaWitness.Std.Cycle.Proof.TimedWaitErrorCalls
import all IsaWitness.Std.Forms.System.TimedWaitForms
import all IsaWitness.Std.Forms.System.TimedWaitForms.Defs
import all IsaWitness.Std.Forms.System.TimedWaitBody.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

open IsaWitness.Std.Forms.System
private theorem timed (i : Bool) (rd : BitVec 5) : BranchOrder (TimedWaitBody.prog i rd) := by
  apply BranchOrder.peek
  intro t
  have hwf : BranchOrder (TimedWaitBody.wait i t) :=
    BranchOrder.call (fun _ h => h) fun _ => BranchOrder.tail BranchTail.done
  refine BranchOrder.test (BranchOrder.choice trivial ?_) hwf
  intro b
  cases b
  · exact hwf
  · exact BranchOrder.stop

private theorem waitInventory {f : Form} {w : FormWitness f} (mem : f ∈ systemTimedWait)
    (canon : fullInventory f = some w) :
    w.effects.calls = [.branchTargetException, .timedWait] ∧
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x) := by
  simp only [systemTimedWait, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change some Wfet.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨rfl, BranchOrder.eodCases Wfet.fullBody Wfet.form.seeIndex [] fun b x =>
      BranchOrder.test (BranchOrder.eod b (timed false x.rd)) (BranchOrder.eod b BranchOrder.fail)⟩
  · change some Wfit.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨rfl, BranchOrder.eodCases Wfit.fullBody Wfit.form.seeIndex [] fun b x =>
      BranchOrder.test (BranchOrder.eod b (timed true x.rd)) (BranchOrder.eod b BranchOrder.fail)⟩

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem systemTimedWait_exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ systemTimedWait) : FormExitFP (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have sets := cen.1.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  have hw : ∀ l ∈ waitStateLocs, l ∈ censusWritesFp d.witness :=
    fun _ hl => List.mem_insert_of_mem (List.mem_append_right _
      (waitState_mem_callWrites (systemTimedWait_calls _ mem _ canon) hl))
  obtain ⟨eq, h⟩ := waitInventory mem canon
  have he : ErrorCalls (censusWritesFp d.witness) d.witness.effects.calls sX @PartTakenTerm := by
    rw [eq]
    intro α a u hk hi hq
    rcases List.mem_cons.mp hk with hb | ht
    · exact btiErrorCalls _ _ @PartTakenTerm a u (List.mem_cons.mpr (.inl hb)) hi hq
    · exact timedWaitErrorCalls _ _ cen.1.2.2.2.1 hw a u ht hi hq
  exact h cs form.1 real d.fields cen.1.2.2.2.1 he calls sets _ scope r trivial
    (formGapCtx H reach form).2

end
end IsaWitness.Std.Cycle.Proof
