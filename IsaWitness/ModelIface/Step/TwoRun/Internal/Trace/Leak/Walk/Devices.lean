/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Memory
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

/-! Paired physical device hooks and public register queries. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem pairedLog (event : Event) :
    SuccessAppends (PreSail.logEvent event : SailM Unit) ∧
      PairedSuccess (PreSail.logEvent event : SailM Unit) := by
  have appended (s : State) :
      AppendsEvents s { s with events := s.events.push event } [event] := Array.toList_push
  constructor
  · intro s t v h
    rw [PreSail.logEvent_apply] at h
    cases h
    exact ⟨[event], appended s⟩
  · intro s t u v a b left right views lrun rrun les res _
    rw [PreSail.logEvent_apply] at lrun rrun
    cases lrun
    cases rrun
    have l := (eventDelta_of_appends les).symm.trans (eventDelta_of_appends (appended s))
    have r := (eventDelta_of_appends res).symm.trans (eventDelta_of_appends (appended t))
    subst left right
    exact ⟨rfl, rfl, ⟨views.regs, views.oracle, views.occurrences⟩, fun _ same => same⟩

theorem pairedPublicStep {α : Type} {action : SailM α} {result : Regs → α} {step : Regs → Regs}
    (runStep : ∀ s, action s = .ok (result s.regs) { s with regs := step s.regs })
    (related : ∀ {r₁ r₂}, UserContentRegsEq r₁ r₂ →
      result r₁ = result r₂ ∧ UserContentRegsEq (step r₁) (step r₂)) :
    SuccessAppends action ∧ PairedSuccess action :=
  noEventPair runStep (fun _ => rfl) (fun _ _ h => by
    have eq := related h.regs
    exact ⟨eq.1, ⟨eq.2, h.oracle, h.occurrences⟩, fun _ same => same⟩)

theorem pairedSpeStart : SuccessAppends (SPEStartCounter SPECounterPosTranslationLatency) ∧
    PairedSuccess (SPEStartCounter SPECounterPosTranslationLatency) := by
  refine pairedPublicStep (result := fun _ => ()) (step := fun r =>
    Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r) SPECounterPosTranslationLatency true)
          r)
    ?_ ?_
  · intro s
    rfl
  · intro r₁ r₂ h
    refine ⟨rfl, ?_⟩
    have value := congrArg Register.SPESampleCounterPending.get h
    change Register.SPESampleCounterPending.get r₂ =
      Register.SPESampleCounterPending.get r₁ at value
    unfold UserContentRegsEq at h ⊢
    simp only [value]
    exact congrArg (Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r₁) SPECounterPosTranslationLatency
       true)) h


theorem pairedSpeStop : SuccessAppends (SPEStopCounter SPECounterPosTranslationLatency) ∧
    PairedSuccess (SPEStopCounter SPECounterPosTranslationLatency) := by
  refine pairedPublicStep (result := fun _ => ()) (step := fun r =>
    let r₁ := Register.SPESampleCounterValid.set
      (vectorUpdate (Register.SPESampleCounterValid.get r) SPECounterPosTranslationLatency true) r
    Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r₁) SPECounterPosTranslationLatency false)
          r₁)
    ?_ ?_
  · intro s
    rfl
  · intro r₁ r₂ h
    refine ⟨rfl, ?_⟩
    have pending := congrArg Register.SPESampleCounterPending.get h
    have valid := congrArg Register.SPESampleCounterValid.get h
    change Register.SPESampleCounterPending.get r₂ = Register.SPESampleCounterPending.get
      r₁ at pending
    change Register.SPESampleCounterValid.get r₂ = Register.SPESampleCounterValid.get r₁ at valid
    have pending_same (r : Regs) (v : Vector Bool 32) :
        Register.SPESampleCounterPending.get (Register.SPESampleCounterValid.set v r) =
          Register.SPESampleCounterPending.get r := by
      rfl
    dsimp only
    simp only [pending_same, pending, valid]
    unfold UserContentRegsEq at h ⊢
    exact congrArg (fun r => Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r₁) SPECounterPosTranslationLatency false)
      (Register.SPESampleCounterValid.set
        (vectorUpdate (Register.SPESampleCounterValid.get r₁) SPECounterPosTranslationLatency true)
            r)) h
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem checkedRegRead {α : Type} (reg : RegisterRef Regs α)
    (same : ∀ {a b}, UserContentRegsEq a b → reg.get a = reg.get b) :
    Checked (ArmFull.readReg reg : SailM α) :=
  pairedPublicStep (result := reg.get) (step := id) (fun _ => rfl) (fun h => ⟨same h, h⟩)

theorem checkedRegWrite {α : Type} (reg : RegisterRef Regs α) (value : α)
    (same : ∀ {a b}, UserContentRegsEq a b → UserContentRegsEq (reg.set value a) (reg.set value b))
        :
    Checked (ArmFull.writeReg reg value : SailM Unit) :=
  pairedPublicStep (result := fun _ => ()) (step := reg.set value) (fun _ => rfl)
      (fun h => ⟨rfl, same h⟩)

theorem checkedClearActiveInterrupt (id : BitVec 32) :
    Checked (__GIC_ClearActiveInterrupt id) := by
  unfold __GIC_ClearActiveInterrupt
  refine checkedBind (checkedRegRead Register.__GIC_Active (fun h =>
    (congrArg Register.__GIC_Active.get h).symm)) ?_
  intro active
  cases active with
  | none => exact pairedPure ()
  | some prior =>
    change Checked (if (__GIC_InterruptID prior == id) = true then
      ArmFull.writeReg Register.__GIC_Active none else pure ())
    split
    · apply checkedRegWrite
      intro a b h
      exact congrArg (Register.__GIC_Active.set none) h
    · exact pairedPure ()

theorem checkedWriteGic (offset : BitVec 16) (data : BitVec 32) : Checked (__WriteGIC offset data)
    :=
  by
  unfold __WriteGIC
  split <;> first
  | exact pairedPure _
  | exact checkedClearActiveInterrupt _
  | apply checkedRegWrite
    intro a b h
    exact congrArg (Register.GICC_CTLR.set data) h


theorem checkedAcknowledgeInterrupt : Checked (__GIC_AcknowledgeInterrupt ()) := by
  unfold __GIC_AcknowledgeInterrupt
  refine checkedBind (checkedRegRead Register.__GIC_Pending (fun h =>
    (congrArg Register.__GIC_Pending.get h).symm)) ?_
  intro pending
  cases pending with
  | none => exact pairedPure _
  | some intid =>
    refine checkedBind (checkedRegWrite Register.__GIC_Pending none (fun h =>
      congrArg (Register.__GIC_Pending.set none) h)) fun _ => ?_
    exact checkedBind (checkedRegWrite Register.__GIC_Active (some intid) (fun h =>
      congrArg (Register.__GIC_Active.set (some intid)) h)) (fun _ => pairedPure _)

theorem checkedReadGic (offset : BitVec 16) (ram : Checked (gic_read_ram 0x1C04#16)) :
    Checked (__ReadGIC offset) := by
  unfold __ReadGIC
  split <;> first
  | exact pairedPure _
  | exact checkedBind ram fun _ => ram
  | exact checkedBind checkedAcknowledgeInterrupt fun value => pairedPure value
  | exact checkedBind
        (checkedRegRead Register.GICC_CTLR (fun h => (congrArg Register.GICC_CTLR.get h).symm))
      (fun _ => checkedRegRead Register.GICC_CTLR
       (fun h => (congrArg Register.GICC_CTLR.get h).symm))


theorem checkedAssert (test : Bool) (msg : String) : Checked (ArmFull.assert test msg : SailM Unit)
    :=
  by
  cases test
  · exact checkedThrow (.Assertion msg)
  · exact pairedPure ()

theorem checkedGicReadRam (offset : BitVec 16)
    (descriptor : Checked (CreateAccDescGPR .MemOp_LOAD false true false)) :
    Checked (gic_read_ram offset) := by
  unfold gic_read_ram
  refine checkedBind descriptor fun acc => ?_
  let pa := Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56
  let req := read_request acc none 4 (Sail.BitVec.zeroExtend pa 64) pa
  refine checkedBind (first := show SailM _ from PreSail.sail_mem_read req)
    ⟨memRead_successAppends req, memRead_pairedSuccess req⟩ ?_
  intro o
  cases o with
  | Ok value => exact pairedPure value.1
  | Err _ => exact checkedBind (checkedAssert false _) fun _ => checkedThrow .Exit

theorem checkedPhysMemReadWithDevices (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
        (descriptor : Checked (CreateAccDescGPR .MemOp_LOAD false true false)) :
    Checked (PhysMemRead ad n acc ti) :=
  checkedPhysMemRead ad n acc ti (checkedReadGic _ (checkedGicReadRam _ descriptor))

theorem checkedPhysMemWriteWithDevices (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (value : BitVec (8 * n)) :
    Checked (PhysMemWrite ad n acc ti value) :=
  checkedPhysMemWrite ad n acc ti value (checkedWriteGic _ _)
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem checkedFeature (feature : Feature) : Checked (IsFeatureImplemented feature) := by
  refine pairedPublicStep (result := fun r => featureAt r feature) (step := id) ?_ ?_
  · exact Exception.isFeatureImplemented_run feature
  · intro a b h
    have same := congrArg Regs.FeatureImpl h
    change b.FeatureImpl = a.FeatureImpl at same
    exact ⟨featureAt_congr same.symm feature, h⟩

theorem checkedHaveRme : Checked (HaveRME ()) := checkedFeature .FEAT_RME

theorem checkedTlbEnabled : Checked (ArmFull.readReg Register.__tlb_enabled : SailM Bool) :=
  checkedRegRead _ (fun h => (congrArg Register.__tlb_enabled.get h).symm)

theorem checkedSpeInFlight : Checked (ArmFull.readReg Register.SPESampleInFlight : SailM Bool) :=
  checkedRegRead _ (fun h => (congrArg Register.SPESampleInFlight.get h).symm)

theorem checkedPstateEl :
    Checked (do let p ← ArmFull.readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) :=
  pairedPublicStep (result := fun r => r.PSTATE.EL) (step := id) (fun _ => rfl)
    (fun h => ⟨(congrArg (fun r : Regs => r.PSTATE.EL) h).symm, h⟩)
end
