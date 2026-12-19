/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Translate
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Scope
open IsaWitness.Std.Leak.V3Scope
@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private structure WSK {α : Type} (m : SailM α) : Prop where
  wn : ScopedWalkQuietV3 TScope m
  ks : KeepsScope TScope m

private theorem WSK.pure {α : Type} (a : α) : WSK (Pure.pure a : SailM α) :=
  ⟨ScopedWalkQuietV3.pure a, (scopedPure a).2⟩

private theorem WSK.bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : WSK m) (next : ∀ a,
    WSK (k a)) :
    WSK (m >>= k) :=
  ⟨ScopedWalkQuietV3.bind h.wn h.ks (fun a => (next a).wn), keepsScopeBind h.ks (fun a => (next
      a).ks)⟩

private theorem WSK.bindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (h : WSK m) (next : ∀ a, reachable a → WSK (k a)) : WSK (m >>= k) :=
  ⟨ScopedWalkQuietV3.bindWhen project h.wn (fun a r => (next a r).wn),
   fun {s t v} hs ran => by
     obtain ⟨a, mid, r1, r2⟩ := bind_success _ _ ran
     obtain ⟨ra, hm⟩ := project hs r1
     exact (next a ra).ks hm r2⟩

private theorem WSK.ite {α : Type} (c : Prop) [Decidable c] {a b : SailM α}
    (ha : c → WSK a) (hb : ¬ c → WSK b) : WSK (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

macro "wsk3_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact WSK.pure _)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine WSK.bind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [ite_eq_right Bool.false_ne_true]
      | refine WSK.ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.readReg; exact ⟨wv3_readReg _, keepsReadRegAny _⟩)
  | (ev_head ArmFull.occLabel; exact ⟨ScopedWalkQuietV3.occLabel _, keepsT (S1WF.ArmFull.occLabel
      _)⟩)
  | (ev_head ArmFull.undefined_bool_at; exact ⟨wv3_unknownBool _, keepsT
      (S1WF.ArmFull.undefined_bool_at _ _)⟩)
  | (ev_head ArmFull.assert; exact ⟨ScopedWalkQuietV3.assert _ _, keepsAssertT _ _⟩)
  | (ev_head SPEStartCounter; exact ⟨ScopedWalkQuietV3.of_preserves_events (speStart_events _),
      skSpeStart.ks⟩)
  | (ev_head SPEStopCounter; exact ⟨ScopedWalkQuietV3.of_preserves_events (speStop_events
      (Int.ofNat _)), skSpeStop.ks⟩)
  | (ev_head start_translation; exact ⟨wv3_startTranslation _, keepsT
      (S1WF.ArmFull.Functions.start_translation _)⟩)
  | (ev_head end_translation; exact ⟨wv3_endTranslation _, keepsT
      (S1WF.ArmFull.Functions.end_translation _)⟩)
  | (ev_head AArch64_CheckDebug; exact ⟨ScopedWalkQuietV3.of_preserves_events (checkDebug_events
      _ _ _), (skCheckDebug _ _ _).ks⟩)
  | (ev_head AArch64_S1Translate; exact ⟨ScopedWalkQuietV3.mono (fun _ hs => hs.1)
      (s1Translate_wne _ _ _ _), keepsT (stageOne_snapshot _ _ _ _ _)⟩)
  | ev_casesOn
  | ev_cases
  | exact ⟨ScopedWalkQuietV3.of_preserves_events (by ev_known_i IsaWitness.Std.Leak.WalkEvents),
      keepsT (by ev_known_i S1WF)⟩)

private theorem fullTranslate_wsk (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) :
    WSK (AArch64_FullTranslate va acc aligned) := by
  unfold AArch64_FullTranslate
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk3_step
  refine WSK.bindWhen (reachable := fun r => r = .Regime_EL20) (fun hs ran => regimeStep acc el
      hs ran)
    ⟨ScopedWalkQuietV3.of_preserves_events (WalkEvents.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  wsk3_step

private theorem translateAddress_wsk (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int)
    (el : acc.el = EL0) :
    WSK (AArch64_TranslateAddress va acc aligned size) := by
  rw [AArch64_TranslateAddress.eq_def]
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk3_step
  ev_jp
  rotate_left
  · wsk3_step
  refine WSK.bindWhen (reachable := fun r => r = .Regime_EL20) (fun hs ran => regimeStep acc el
      hs ran)
    ⟨ScopedWalkQuietV3.of_preserves_events (WalkEvents.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk3_step
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk3_step
  refine WSK.bind (fullTranslate_wsk va acc aligned el) (fun _ => ?_)
  refine WSK.bind ?_ (fun _ => ?_)
  · wsk3_step
  refine WSK.bindWhen (reachable := fun b => b = false) ?_ ?_ ?_
  · intro s t a hs ran
    simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    exact ⟨rfl, hs⟩
  · refine ⟨ScopedWalkQuietV3.congr (n := (Pure.pure false : SailM Bool))
      (fun s hs => by
        simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte])
      (ScopedWalkQuietV3.pure false),
      fun hs ran => by
        simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at ran
        cases ran; exact hs⟩
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  wsk3_step

public section

namespace IsaWitness.Std.Leak

/-- Under the release walk controls (`EL2&0`, `TLB off`, `RME off`, `MDE = HDE = 0`), every event
emitted by `AArch64_TranslateAddress` for an EL0 access has one of the three `WalkEventShape`
shapes (4-byte GIC MMIO read at `GIC_BASE`, TTW read, or TTW write). -/
theorem translateAddress_walkEventShape (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (s u : State) (ad : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad u) :
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventShape e :=
  (translateAddress_wsk va acc aligned size el).wn s ad u ⟨⟨htlb, hrme⟩, hreg, hmde, hhde⟩ hrun

/-- Generic event-predicate closure: for any `P : Event → Prop` satisfying `WalkEventPred P`,
every event emitted by `AArch64_TranslateAddress` under release walk controls satisfies `P`. -/
theorem translateAddress_walkEventP {P : Event → Prop} (hP : WalkEventPred P)
    (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (s u : State) (ad : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad u) :
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, P e :=
  let ⟨hp, hev⟩ :=
    translateAddress_walkEventShape va acc aligned size el s u ad htlb hrme hreg hmde hhde hrun
  ⟨hp, fun e he => hP.of_shape (hev e he)⟩

/-- Under the release walk controls (`EL2&0`, `TLB off`, `RME off`, `MDE = HDE = 0`), every event
emitted by `AArch64_TranslateAddress` for an EL0 access satisfies `WalkEventV3` (either a
GIC MMIO read or a non-explicit event with empty `dataVATraceV3`). -/
theorem translateAddress_walkEventV3 (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (s u : State) (ad : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad u) :
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventV3 e :=
  translateAddress_walkEventP walkEventPred_V3 va acc aligned size el s u ad htlb hrme hreg hmde
    hhde hrun


end IsaWitness.Std.Leak
end
end
