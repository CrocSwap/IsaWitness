/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbLevel
public import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.Std.Kit.Tools.NoUser
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import all IsaWitness.Std.Arch.Exception.Internal.Tail

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

private def entryLevelControls (s : State) :=
  (s.regs.PSTATE.nRW, haltedB s.regs, (s.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32,
    featureAt s.regs .FEAT_TME, s.regs.TSTATE.depth)

private def ReadyAt (s : State) : Prop :=
  s.regs.PSTATE.nRW = 0#1 ∧ haltedB s.regs = false ∧ CatchQuiet s ∧
    (featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)

private theorem ready_same {s t : State} (same : entryLevelControls t = entryLevelControls s) : ReadyAt s → ReadyAt t := by
  simp only [entryLevelControls, Prod.mk.injEq] at same
  obtain ⟨a64, halt, catchBits, tme, depth⟩ := same
  intro ready
  simpa only [ReadyAt, CatchQuiet, a64, halt, catchBits, tme, depth] using ready

private def GoodPrefix {α : Type} (action : SailM α) : Prop :=
  NoUser action ∧ Preserves entryLevelControls action

private def ElevatedUser (action : SailM Unit) : Prop :=
  ∀ s err t, ReadyAt s → action s = .error (.User err) t → err = .Error_ExceptionTaken () ∧ t.regs.PSTATE.EL ≠ EL0

private theorem prefix_bind {α β : Type} {head : SailM α} {tail : α → SailM β}
    (first : GoodPrefix head) (next : ∀ value, GoodPrefix (tail value)) :
    GoodPrefix (head >>= tail) :=
  ⟨nu_bind _ _ first.1 fun a => (next a).1,
    bind_preserves _ _ _ first.2 fun a => (next a).2⟩

private theorem prefix_ite {α : Type} (condition : Prop) [Decidable condition] (yes no : SailM α)
    (left : GoodPrefix yes) (right : GoodPrefix no) : GoodPrefix (ite condition yes no) := by
  split
  · exact left
  · exact right

private theorem prefix_ok {α : Type} (action : SailM α)
    (ran : ∀ s, ∃ value t, action s = .ok value t ∧ entryLevelControls t = entryLevelControls s) :
    GoodPrefix action := by
  refine ⟨nu_ok action (fun s => ?_), fun s => ?_⟩
  · obtain ⟨v, t, ok, _⟩ := ran s
    exact ⟨v, t, ok⟩
  · obtain ⟨_, _, ok, same⟩ := ran s
    simpa only [ok, stateOf] using same

private theorem prefix_read {α : Type} (reg : RegisterRef Regs α) :
    GoodPrefix (readReg reg : SailM α) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem prefix_pure {α : Type} (value : α) :
    GoodPrefix (pure value : SailM α) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem pollRoute_assert (truth : Bool) (location : String) :
    GoodPrefix (ArmFull.assert truth location) := by
  cases truth
  · refine ⟨?_, fun _ => rfl⟩
    intro _ _ _ actual
    cases actual
  · exact prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem pollRoute_haveEL (target : BitVec 2) : GoodPrefix (HaveEL target) := by
  apply prefix_ok
  intro s
  exact ⟨_, s, haveEL_run target s, rfl⟩

source_no_user el2EnabledRoute_noUser : EL2Enabled ()

private theorem pollRoute_el2Enabled : GoodPrefix (EL2Enabled ()) :=
  ⟨el2EnabledRoute_noUser, fun s => congrArg (fun r => entryLevelControls {s with regs := r}) (Iesb.el2Enabled_regs s)⟩

private theorem pollRoute_addr : GoodPrefix (ThisInstrAddr 64) := by
  apply prefix_ok
  intro s
  exact ⟨_, s, thisInstrAddr_run s, rfl⟩

private theorem pollRoute_syndrome (e : Exception) : GoodPrefix (ExceptionSyndrome e) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

source_no_user pollClear_noUser : ClearPendingVirtualSError ()
source_projection_frame pollClear_frame : ClearPendingVirtualSError () using entryLevelControls
source_no_user pollSyndrome_noUser : fun esb => AArch64_PhysicalSErrorSyndrome esb

private theorem pollRoute_clear : GoodPrefix (ClearPendingVirtualSError ()) :=
  ⟨pollClear_noUser, pollClear_frame⟩

private theorem pollRoute_physicalSyndrome (esb : Bool) : GoodPrefix (AArch64_PhysicalSErrorSyndrome esb) :=
  ⟨pollSyndrome_noUser esb, fun s =>
    congrArg (fun r => entryLevelControls {s with regs := r}) (physicalSyndrome_regs esb s)⟩

private theorem pollRoute_feature (feature : Feature) : GoodPrefix (IsFeatureImplemented feature) := by
  apply prefix_ok
  intro s
  exact ⟨_, s, feature_run feature s, rfl⟩

private theorem pollRoute_occ (site : Nat) : GoodPrefix (PreSail.occLabel site : SailM ChoiceLabel) := by
  apply prefix_ok
  intro s
  exact ⟨_, _, occLabel_run _ _, rfl⟩

private theorem pollRoute_undefBool (label : ChoiceLabel) : GoodPrefix (undefined_bool_at label ()) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem pollRoute_undefBV (label : ChoiceLabel) (width : Nat) :
    GoodPrefix (undefined_bitvector_at label width) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem pollRoute_aarch32 (el : BitVec 2) : GoodPrefix (ELUsingAArch32 el) :=
  ⟨Iesb.entryLevelQuery_noUser el, fun s =>
    congrArg (fun r => entryLevelControls {s with regs := r}) (Iesb.elUsingAArch32_regs el s)⟩

private theorem pollRoute_unreachable : GoodPrefix (Unreachable ()) := by
  refine ⟨?_, fun _ => rfl⟩
  intro _ _ _ actual
  cases actual

private theorem pollRoute_impEdge : GoodPrefix (__IMPDEF_boolean "Edge-triggered SError") :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

local macro "prefix_level_step" : tactic => `(tactic| first
  | with_reducible refine prefix_bind ?_ (fun _ => ?_)
  | with_reducible refine prefix_ite _ _ _ ?_ ?_
  | with_reducible exact prefix_read _
  | with_reducible exact prefix_pure _
  | with_reducible exact pollRoute_haveEL _
  | with_reducible exact pollRoute_el2Enabled
  | with_reducible exact pollRoute_feature _
  | with_reducible exact pollRoute_occ _
  | with_reducible exact pollRoute_undefBool _
  | with_reducible exact pollRoute_undefBV _ _
  | with_reducible exact pollRoute_aarch32 _
  | with_reducible exact pollRoute_unreachable
  | with_reducible exact pollRoute_impEdge)

private theorem pollRoute_host : GoodPrefix (IsInHost ()) := by
  unfold IsInHost ELIsInHost HaveVirtHostExt
  repeat prefix_level_step

private theorem pollRoute_edge : GoodPrefix (IsSErrorEdgeTriggered ()) := by
  unfold IsSErrorEdgeTriggered HaveDoubleFaultExt
  repeat prefix_level_step

private theorem pollRoute_impBits : GoodPrefix (__IMPDEF_bits 25 "Virtual SError syndrome") :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem elevated_bind {α : Type} {head : SailM α} {tail : α → SailM Unit}
    (first : GoodPrefix head) (next : ∀ value, ElevatedUser (tail value)) :
    ElevatedUser (head >>= tail) := by
  intro s err t ready actual
  obtain ⟨value, cut, selected, tail⟩ := bind_user actual (first.1 s)
  have frame := success_projection entryLevelControls _ first.2 s cut value selected
  exact next value cut err t (ready_same frame ready) tail

private theorem elevated_ite (condition : Prop) [Decidable condition] (yes no : SailM Unit)
    (left : ElevatedUser yes) (right : ElevatedUser no) : ElevatedUser (ite condition yes no) := by
  split
  · exact left
  · exact right

private theorem elevated_terminal (target : BitVec 2) (record : ExceptionRecord)
    (returnPC : BitVec 64) (vector : Int) :
    ElevatedUser (AArch64_TakeException target record returnPC vector) := by
  intro s err t ready actual
  obtain ⟨a64, awake, quiet, tx⟩ := ready
  exact Iesb.takeException_takenAbove_of_observed a64 awake quiet tx actual

local macro "route_level_step" : tactic => `(tactic| first
  | with_reducible exact elevated_terminal _ _ _ _
  | with_reducible refine elevated_bind ?_ (fun _ => ?_)
  | with_reducible refine elevated_ite _ _ _ ?_ ?_
  | with_reducible refine prefix_bind ?_ (fun _ => ?_)
  | with_reducible refine prefix_ite _ _ _ ?_ ?_
  | with_reducible exact prefix_read _
  | with_reducible exact prefix_pure _
  | with_reducible exact pollRoute_haveEL _
  | with_reducible exact pollRoute_el2Enabled
  | with_reducible exact pollRoute_addr
  | with_reducible exact pollRoute_syndrome _
  | with_reducible exact pollRoute_assert _ _
  | with_reducible exact pollRoute_host
  | with_reducible exact pollRoute_clear
  | with_reducible exact pollRoute_edge
  | with_reducible exact pollRoute_physicalSyndrome _
  | with_reducible exact pollRoute_impBits
  | with_reducible exact pollRoute_feature _
  | with_reducible exact pollRoute_occ _
  | with_reducible exact pollRoute_undefBool _
  | with_reducible exact pollRoute_undefBV _ _)

private theorem physicalIRQ_elevated :
    ElevatedUser (physicalIRQRoute AArch64_TakeException ()) := by
  unfold physicalIRQRoute
  repeat route_level_step

private theorem virtualIRQ_elevated :
    ElevatedUser (virtualIRQRoute AArch64_TakeException ()) := by
  unfold virtualIRQRoute
  repeat route_level_step

private theorem physicalFIQ_elevated :
    ElevatedUser (physicalFIQRoute AArch64_TakeException ()) := by
  unfold physicalFIQRoute
  repeat route_level_step

private theorem virtualFIQ_elevated :
    ElevatedUser (virtualFIQRoute AArch64_TakeException ()) := by
  unfold virtualFIQRoute
  repeat route_level_step

private theorem physicalSError_elevated (esb : Bool) :
    ElevatedUser (physicalSErrorRoute AArch64_TakeException esb) := by
  unfold physicalSErrorRoute
  repeat route_level_step

private theorem virtualSError_elevated :
    ElevatedUser (virtualSErrorRoute AArch64_TakeException ()) := by
  unfold virtualSErrorRoute HaveRASExt
  repeat route_level_step

/-- The observed architectural outcome of a stock interrupt route is
above EL0, using the debug and transaction controls at the actual entry. -/
theorem ordinaryInterrupt_elevated {s t : State} {e : exception}
    {kind : Exception} {virtual esb : Bool}
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (width : s.regs.PSTATE.nRW = 0#1) (running : haltedB s.regs = false)
    (quiet : CatchQuiet s)
    (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (actual : ordinaryInterruptCaller kind virtual esb s = .error (.User e) t) :
    t.regs.PSTATE.EL ≠ EL0 := by
  rw [← ordinaryInterruptRoute_agrees kind virtual esb supported] at actual
  have ready : ReadyAt s := ⟨width, running, quiet, noTx⟩
  rcases supported with rfl | rfl | rfl <;> cases virtual <;>
    simp only [ordinaryInterruptRoute, Bool.false_eq_true, ite_true, ite_false] at actual
  · exact (physicalIRQ_elevated s e t ready actual).2
  · exact (virtualIRQ_elevated s e t ready actual).2
  · exact (physicalFIQ_elevated s e t ready actual).2
  · exact (virtualFIQ_elevated s e t ready actual).2
  · exact (physicalSError_elevated esb s e t ready actual).2
  · exact (virtualSError_elevated s e t ready actual).2

end IsaWitness.Std.Exception
end
