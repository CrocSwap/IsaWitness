/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1TranslateQueries2
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LeafAttributes
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1Translate
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Regime
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
/-! Paired, scoped `AArch64_TranslateAddress` for EL0 accesses under the release walk controls
    (EL2&0 regime,
MDSCR_EL1.MDE = 0, EDSCR.HDE = 0, TLB modelling and RME off), and `walkLeak_of_releaseControls`. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Tools.ReadCongr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


/-- Release scope for the address translator. -/
def TScope (s : State) : Prop :=
  WalkOff s ∧ IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

theorem snapshot_regs {s t : State} (h : walkSnapshot t = walkSnapshot s) :
    t.regs = walkReg.set t.regs s.regs :=
  ((walkReg_eq s.regs t.regs).trans (patch_actual h)).symm

theorem TScope.keep {s t : State} (h : TScope s)
    (frame : walkSnapshot t = walkSnapshot s) : TScope t := by
  obtain ⟨off, reg, mde, hde⟩ := h
  have e := snapshot_regs frame
  refine ⟨off.keep frame, ?_, ?_, ?_⟩
  · rw [IsaWitness.Std.Leak.WalkRegime.regime0_congr off.2
      (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
      (by rw [e]; rfl) (by rw [e]; rfl)]
    exact reg
  · rw [e]; exact mde
  · rw [e]; exact hde

theorem keepsT {α : Type} {m : SailM α} (frame : Preserves walkSnapshot m) : KeepsScope TScope m :=
  fun hs actual => hs.keep (success_projection walkSnapshot _ frame _ _ _ actual)

theorem scopedT {α : Type} {m : SailM α} (h : ScopedChecked WalkOff m) : ScopedChecked TScope m :=
  ⟨fun hs r => h.1 hs.1 r, fun hs ht p r1 r2 a1 a2 rd => h.2 hs.1 ht.1 p r1 r2 a1 a2 rd⟩

theorem keepsReadRegAny {α : Type} {scope : State → Prop} (reg : RegisterRef Regs α) :
    KeepsScope scope (ArmFull.readReg reg : SailM α) := by
  intro s t a off ran
  have frame : t = s := by
    simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Bind.bind] at ran
    first
    | (cases ran; rfl)
    | (injection ran with _ h; exact h.symm)
  exact frame ▸ off

theorem keepsAssertT (test : Bool) (msg : String) : KeepsScope TScope (ArmFull.assert test msg) :=
  by
  cases test
  · intro s t v h ran
    cases ran
  · exact (scopedPure ()).2

macro "t_step" : tactic => `(tactic| repeat'
  first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head AArch64_S1Translate; first
      | exact scopedT (scopedS1Translate _ _ _ _)
      | exact keepsT (stageOne_snapshot _ _ _ _ _))
  | (ev_head Pure.pure; first | exact (scopedPure _).1 | exact (scopedPure _).2)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine scopedBind ?_ ?_ (fun _ => ?_)
      | refine keepsScopeBind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [if_neg Bool.false_ne_true]
      | split)
  | (ev_head ArmFull.assert; first
      | exact checkedToScoped (checkedAssert _ _)
      | exact keepsAssertT _ _)
  | (ev_head ArmFull.occLabel; first
      | exact checkedToScoped (pairedOccLabel _)
      | exact keepsT (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact checkedToScoped (checkedUnknownVector _ _)
      | exact keepsT (S1WF.ArmFull.undefined_bitvector_at _ _))
  | (ev_head ArmFull.readReg; first
      | exact checkedToScoped checkedSpeInFlight
      | exact checkedToScoped (checkedBank64 _ (by decide) (by decide) (by decide) (by decide))
      | exact checkedToScoped (checkedRegRead _ (fun h => (congrArg _ h).symm))
      | exact keepsReadRegAny _)
  | (ev_head ArmFull.undefined_bool_at; first
      | exact checkedToScoped (checkedUnknownBool _)
      | exact keepsT (S1WF.ArmFull.undefined_bool_at _ _))
  | exact checkedToScoped (by ev_known_i C6WalkQueryLeaf)
  | exact checkedToScoped (by ev_known_i C6WalkOracleLeaf)
  | exact keepsT (by ev_known_i S1WF)
  | (intro x)
  | ev_casesOn
  | ev_cases)

theorem regimeStep (acc : AccessDescriptor) (el : acc.el = EL0) {s t : State} {r : Regime}
    (hs : TScope s) (ran : TranslationRegime acc.el s = .ok r t) : r = .Regime_EL20 ∧ TScope t := by
  refine ⟨?_, keepsT (S1WF.ArmFull.Functions.TranslationRegime _) hs ran⟩
  have reg := hs.2.1
  rw [el] at ran
  unfold IsaWitness.Std.Translate.runVal at reg
  rw [ran] at reg
  exact Option.some.inj reg

theorem scopedFullTranslate (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) :
    ScopedChecked TScope (AArch64_FullTranslate va acc aligned) := by
  unfold AArch64_FullTranslate
  refine scopedBind ?_ ?_ (fun _ => ?_)
  · t_step
  · t_step
  refine scopedBindWhen (reachable := fun r => r = .Regime_EL20)
      (fun hs ran => regimeStep acc el hs ran)
    (checkedToScoped (C6WalkQueryLeaf.ArmFull.Functions.TranslationRegime _)) ?_
  rintro r rfl
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  t_step


structure SK {α : Type} (m : SailM α) : Prop where
  sc : ScopedChecked TScope m
  ks : KeepsScope TScope m

theorem SK.pure {α : Type} (a : α) : SK (Pure.pure a : SailM α) := ⟨(scopedPure a).1,
    (scopedPure a).2⟩

theorem SK.bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : SK m) (next : ∀ a, SK (k a)) :
    SK (m >>= k) :=
  ⟨scopedBind h.sc h.ks (fun a => (next a).sc), keepsScopeBind h.ks (fun a => (next a).ks)⟩

theorem SK.bindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (h : SK m) (next : ∀ a, reachable a → SK (k a)) : SK (m >>= k) := by
  refine ⟨scopedBindWhen project h.sc (fun a r => (next a r).sc), ?_⟩
  intro s t v hs ran
  obtain ⟨a, mid, r1, r2⟩ := bind_success _ _ ran
  obtain ⟨ra, hm⟩ := project hs r1
  exact (next a ra).ks hm r2

theorem pure_inv {α : Type} {x a : α} {s t : State} (h : (Pure.pure x : SailM α) s = .ok a t) :
    a = x ∧ t = s := by
  injection h with h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem TScope.ofRegs {s t : State} (h : TScope s)
    (tlb : Register.__tlb_enabled.get t.regs = Register.__tlb_enabled.get s.regs)
    (fi : t.regs.FeatureImpl = s.regs.FeatureImpl)
    (el : t.regs.PSTATE.EL = s.regs.PSTATE.EL)
    (scr3 : t.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3 = s.regs.bank_BitVec_64
     Bank_BitVec_64.SCR_EL3)
    (scr : t.regs.bank_BitVec_32 Bank_BitVec_32.SCR = s.regs.bank_BitVec_32 Bank_BitVec_32.SCR)
    (hcr : t.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2 = s.regs.bank_BitVec_64
     Bank_BitVec_64.HCR_EL2)
    (mdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs)
    (edscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs) : TScope t := by
  obtain ⟨off, reg, mde, hde⟩ := h
  refine ⟨⟨tlb.trans off.1, (featureAt_congr fi _).trans off.2⟩, ?_, mdscr ▸ mde, edscr ▸ hde⟩
  rw [IsaWitness.Std.Leak.WalkRegime.regime0_congr off.2
    el.symm scr3.symm scr.symm hcr.symm fi.symm]
  exact reg

theorem keepsWritePending (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) s =
      .ok () {s with regs := Register.SPESampleCounterPending.set v s.regs} := rfl
  rw [e] at ran
  cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

theorem keepsWriteValid (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) s =
      .ok () {s with regs := Register.SPESampleCounterValid.set v s.regs} := rfl
  rw [e] at ran
  cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

theorem skSpeStart : SK (SPEStartCounter SPECounterPosTranslationLatency) := by
  refine ⟨checkedToScoped pairedSpeStart, ?_⟩
  unfold SPEStartCounter
  exact keepsScopeBind (keepsAssertT _ _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _))

theorem skSpeStop : SK (SPEStopCounter SPECounterPosTranslationLatency) := by
  refine ⟨checkedToScoped pairedSpeStop, ?_⟩
  unfold SPEStopCounter
  exact keepsScopeBind (keepsReadRegAny _) (fun _ => keepsScopeBind (keepsWriteValid _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _)))

theorem mdeTail (b : Bool) {s t : State} {a : Bool} (hs : TScope s)
    (ran : (if b = true then (do
        let w ← (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64))
        Pure.pure
            (_get_MDSCR_EL1_Type_MDE w == 1#1)) else Pure.pure false : SailM Bool) s = .ok a t) :
    a = false ∧ TScope t := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := pure_inv ran
    exact ⟨rfl, hs⟩
  · simp only [↓reduceIte] at ran
    obtain ⟨w, s3, r5, r6⟩ := bind_success _ _ ran
    have e : (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64)) s =
        .ok (Register.MDSCR_EL1.get s.regs) s := rfl
    rw [e] at r5
    cases r5
    obtain ⟨rfl, rfl⟩ := pure_inv r6
    refine ⟨?_, hs⟩
    rw [hs.2.2.1]
    rfl

macro "sk_one" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact SK.pure _)
  | (ev_head SPEStartCounter; exact skSpeStart)
  | (ev_head SPEStopCounter; exact skSpeStop)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine SK.bind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [if_neg Bool.false_ne_true]
      | split)
  | (constructor <;> t_step <;> done)
  | (intro x)
  | ev_casesOn
  | ev_cases)

macro "sk_step0" : tactic => `(tactic| repeat' sk_one)

theorem skCheckDebug (va : BitVec 64) (acc : AccessDescriptor) (size : Int) :
    SK (AArch64_CheckDebug va acc size) := by
  unfold AArch64_CheckDebug
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step0
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step0
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step0
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step0
  repeat ev_jp
  refine SK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
  · intro s t a hs ran
    split at ran
    · dsimp only at ran
      obtain ⟨ss, s1, r1, r2⟩ := bind_success _ _ ran
      have h1 := keepsT (S1WF.ArmFull.Functions.CurrentSecurityState ()) hs r1
      obtain ⟨b, s2, r3, r4⟩ := bind_success _ _ r2
      have h2 := keepsT (S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom _ _ _) h1 r3
      exact mdeTail b h2 r4
    · obtain ⟨b, s2, r3, r4⟩ := bind_success _ _ ran
      have h2 := keepsT (S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hs r3
      exact mdeTail b h2 r4
  · sk_step0
  rintro _ rfl
  refine SK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
  · intro s t a hs ran
    have hk := keepsT (S1WF.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) hs ran
    refine ⟨?_, hk⟩
    unfold HaltOnBreakpointOrWatchpoint at ran
    obtain ⟨allowed, s0, q1, q2⟩ := bind_success _ _ ran
    have q1' : HaltingAllowed () s = .ok allowed s0 := q1
    have h0 := keepsT (S1WF.ArmFull.Functions.HaltingAllowed ()) hs q1'
    have hde : (_get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s0.regs) == 1#1) = false := by
      have hf := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s0.regs)
        (BitVec.slice (Register.MDCCSR_EL0.get s0.regs) 29 2)).1
      simp only [IsaWitness.Std.Exception.edscrB] at hf ⊢
      rw [hf, h0.2.2.2]
      rfl
    dsimp only at q2
    cases allowed
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at q2
      exact (pure_inv q2).1
    · simp only [↓reduceIte] at q2
      obtain ⟨c, s1, r1, r2⟩ := bind_success _ _ q2
      obtain ⟨w, s0', q3, q4⟩ := bind_success _ _ r1
      rw [IsaWitness.Std.Exception.edscr_read_run] at q3
      cases q3
      obtain ⟨rfl, rfl⟩ := pure_inv q4
      rw [hde] at r2
      simp only [Bool.false_eq_true, ↓reduceIte] at r2
      exact (pure_inv r2).1
  · sk_step0
  rintro _ rfl
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact SK.pure _

macro "sk_step" : tactic => `(tactic| repeat'
  first
  | (ev_head AArch64_CheckDebug; exact skCheckDebug _ _ _)
  | sk_one)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.Decode.CacheWalk.stageOne_snapshot,\
    IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot" in
source_footprint_frame fullTranslate_snapshot :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) =>
    AArch64_FullTranslate va acc aligned) using walkSnapshot

theorem skTranslateAddress (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (el : acc.el = EL0) : SK (AArch64_TranslateAddress va acc aligned size) := by
  unfold AArch64_TranslateAddress
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step
  ev_jp
  rotate_left
  · sk_step
  refine SK.bindWhen (reachable := fun r => r = .Regime_EL20)
      (fun hs ran => regimeStep acc el hs ran)
    ⟨checkedToScoped (C6WalkQueryLeaf.ArmFull.Functions.TranslationRegime _),
      keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step
  refine SK.bind ⟨scopedFullTranslate _ _ _ el, keepsT (fullTranslate_snapshot _ _ _)⟩ (fun _ => ?_)
  refine SK.bind ?_ (fun _ => ?_)
  · sk_step
  refine SK.bindWhen (reachable := fun b => b = false) ?_ ?_ ?_
  · intro s t a hs ran
    simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    exact ⟨rfl, hs⟩
  · refine ⟨scopedCongr (n := (Pure.pure false : SailM Bool))
      (fun s hs => ?_) (scopedPure false).1, ?_⟩
    · simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · intro s t a hs ran
      simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at ran
      cases ran
      exact hs
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  sk_step


end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option autoImplicit false

@[expose] public section

/-- C6-WALK from the release controls: host regime EL2&0 for EL0 and debug quiet (MDE = HDE = 0). -/
theorem walkLeak_of_releaseControls (release : State → Prop)
    (controls : ∀ s, release s →
      IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    IsaWitness.Std.Leak.WalkLeakDetermined release := by
  refine walkLeak_of_scopedTranslator release TScope ?_
    (fun va acc aligned size el => (skTranslateAddress va acc aligned size el).sc)
  intro s t rel tlb rme regs
  obtain ⟨reg, mde, hde⟩ := controls s rel
  have hs : TScope s := ⟨⟨tlb, rme⟩, reg, mde, hde⟩
  refine ⟨hs, TScope.ofRegs hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (unfold IsaWitness.Std.Leak.UserContentRegsEq at regs; rw [regs]; rfl)

end
end
