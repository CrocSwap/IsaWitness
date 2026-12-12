/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Cycle.Proof.SystemTable
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.Registers.Defs
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Immediate.Defs
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.ImmediateComplete.Defs
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.ErrorOrder
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Forms.System
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
open FaultOrder

private theorem lastSys {α : Type} {c : State → Call α}
    (ht : ∀ s, PartTakenTerm (c s)) (ha : ∀ s, FaultArg s (c s)) :
    FaultOrder (.call c fun _ => .done) :=
  ⟨Or.inr ⟨ht, fun _ => ⟨Prog.Calls.done, Prog.Raises.done⟩⟩,
    fun _ => And.intro (fun s _ => ha s) (fun _ => trivial)⟩

open MsrImmediate
private theorem orderWrite (field : PSTATEField) (operand : BitVec 4) :
    FaultOrder (writePState field operand) :=
  lastSys (fun _ => trivial) (fun _ => trivial)

private theorem orderDaif (field : PSTATEField) (operand : BitVec 4) : FaultOrder (daif field operand) := by
  have base := orderWrite field operand
  have trap (el : BitVec 2) : FaultOrder (trapThen el (writePState field operand)) :=
    FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => base)
  have allTraps : FaultOrder (daifTrap field operand) := by
    unfold daifTrap
    apply SimdControlFacts.askEL2 FaultOrder.closed
    intro enabled
    cases enabled
    · exact trap EL1
    · exact FaultOrder.closed.test (trap EL2) (trap EL1)
  unfold daif
  apply SimdControlFacts.askHost FaultOrder.closed
  intro host
  cases host
  · exact FaultOrder.closed.test allTraps base
  · exact allTraps

private theorem orderSelected (op2 : BitVec 3) (operand : BitVec 4) :
    FaultOrder (selected op2 operand) := by
  have gated (feat : Feature) (f : PSTATEField) : FaultOrder (featureGate feat f operand) :=
    FaultOrder.closed.test (orderWrite _ _) (FaultOrder.fail)
  rcases opCases op2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [selected] <;>
    repeat' first | exact gated _ _ | exact FaultOrder.fail | exact orderDaif _ _ | split

private theorem orderContinuation (op1 op2 : BitVec 3) (operand : BitVec 4) :
    FaultOrder (continuation op1 op2 operand) := by
  unfold continuation
  apply FaultOrder.closed.bump
  split
  · exact FaultOrder.closed.bump (orderSelected _ _)
  · exact FaultOrder.fail

private theorem orderBody (b : Bool) (x : Fields) : FaultOrder (fullBody b x) := by
  unfold fullBody
  split
  · exact FaultOrder.fail
  · have base : FaultOrder (complete x) :=
      FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => orderContinuation _ _ _)
    exact FaultOrder.eod b base

private theorem orderMrs (b : Bool) (x : Mrs.Fields) : FaultOrder (Mrs.keyedBody b x) := by
  have full : FaultOrder (Mrs.fullBody b x) :=
    FaultOrder.eod b (FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ =>
      lastSys (fun _ => trivial) (fun _ => trivial))
  unfold Mrs.keyedBody
  split
  · exact FaultOrder.eod b (lastSys (fun _ => trivial) (fun _ => trivial))
  · exact full

private theorem orderMsr (b : Bool) (x : Msr.Fields) : FaultOrder (Msr.keyedBody b x) := by
  have full : FaultOrder (Msr.fullBody b x) :=
    FaultOrder.eod b (FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ =>
      lastSys (fun _ => trivial) (fun _ => trivial))
  unfold Msr.keyedBody
  split
  · split
    · exact FaultOrder.eod b (lastSys (fun _ => trivial) (fun _ => trivial))
    · exact full
  · exact full

private theorem orderPair (b : Bool) (x : Sysp.Fields) : FaultOrder (Sysp.fullBody b x) := by
  unfold Sysp.fullBody
  refine FaultOrder.closed.test (FaultOrder.eod b ?_) (FaultOrder.eod b FaultOrder.fail)
  split
  · exact FaultOrder.fail
  · exact FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ =>
      FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => FaultOrder.done

/-- Use exactly the inventory variants, including unkeyed SYS and keyed MRS/MSR. -/
theorem systemSys_order {f : Form} {w : FormWitness f} (mem : f ∈ systemSys)
    (canon : fullInventory f = some w) :
    (∀ k ∈ w.effects.calls, k ∈ [CallKind.branchTargetException, .sys, .userSys,
      .sysInstr128, .systemAccessTrap]) ∧
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  simp only [systemSys, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · change some Mrs.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases Mrs.keyedBody Mrs.form.seeIndex [] orderMrs⟩
  · change some Msr.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases Msr.keyedBody Msr.form.seeIndex [] orderMsr⟩
  · change some MsrImmediate.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases MsrImmediate.fullBody MsrImmediate.form.seeIndex [] orderBody⟩
  · change some Sys.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases Sys.fullBody Sys.form.seeIndex [] fun b _ =>
      FaultOrder.eod b (FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ =>
        FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => FaultOrder.done)⟩
  · change some Sysl.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases Sysl.fullBody Sysl.form.seeIndex [] fun b _ =>
      FaultOrder.eod b (FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ =>
        FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => FaultOrder.done)⟩
  · change some Sysp.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact ⟨by decide +kernel, FaultOrder.eodCases Sysp.fullBody Sysp.form.seeIndex [] orderPair⟩

end
end IsaWitness.Std.Cycle.Proof
