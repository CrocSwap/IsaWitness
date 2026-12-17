/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeS1
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame

/-!
# `WalkCongr.EdscrHdeTranslate`: `EdscrHdeIndepOn TScope` for `AArch64_TranslateAddress`

Add-only port of `WalkCongr/Translate.lean` to `EdscrHdeIndepOn TScope`, proving
`translateAddress_edscrHdeIndep`, `ifetchAcc_edscrHdeEq`, `inScope_edscrHdeEq`, and
`walkLeak_of_releaseControls_weakHDE` (over `WalkRegsEqHDE`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

private theorem keepsT {α : Type} {m : SailM α} (frame : Preserves walkSnapshot m) :
    KeepsScope TScope m :=
  fun hs actual => hs.keep (success_projection walkSnapshot _ frame _ _ _ actual)

private theorem keepsReadRegAny {α : Type} {scope : State → Prop} (reg : RegisterRef Regs α) :
    KeepsScope scope (ArmFull.readReg reg : SailM α) := by
  intro s t a hs ran
  have frame : t = s := by
    simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Bind.bind] at ran
    first
    | (cases ran; rfl)
    | (injection ran with _ h; exact h.symm)
  exact frame ▸ hs

private theorem keepsAssertT (test : Bool) (msg : String) :
    KeepsScope TScope (ArmFull.assert test msg) := by
  intro s t a hs ran
  unfold ArmFull.assert PreSail.assert at ran
  split at ran
  · cases ran; exact hs
  · cases ran

private theorem keepsWritePending (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) s =
      .ok () { s with regs := Register.SPESampleCounterPending.set v s.regs } := rfl
  rw [e] at ran; cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

private theorem keepsWriteValid (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) s =
      .ok () { s with regs := Register.SPESampleCounterValid.set v s.regs } := rfl
  rw [e] at ran; cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

private theorem pure_inv {α : Type} {x a : α} {s t : State}
    (h : (Pure.pure x : SailM α) s = .ok a t) : a = x ∧ t = s := by
  injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

private theorem regimeStep (acc : AccessDescriptor) (el : acc.el = EL0) {s t : State}
    {r : Regime} (hs : TScope s) (ran : TranslationRegime acc.el s = .ok r t) :
    r = .Regime_EL20 ∧ TScope t := by
  refine ⟨?_, keepsT (S1WF.ArmFull.Functions.TranslationRegime _) hs ran⟩
  have reg := hs.2.1
  rw [el] at ran
  unfold IsaWitness.Std.Translate.runVal at reg
  rw [ran] at reg
  exact Option.some.inj reg

private theorem mdeTail (b : Bool) {s t : State} {a : Bool} (hs : TScope s)
    (ran : (if b = true then (do
        let w ← (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64))
        Pure.pure (_get_MDSCR_EL1_Type_MDE w == 1#1)) else Pure.pure false : SailM Bool) s =
      .ok a t) : a = false ∧ TScope t := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := pure_inv ran
    exact ⟨rfl, hs⟩
  · simp only [↓reduceIte] at ran
    obtain ⟨w, s3, r5, r6⟩ := bind_success _ _ ran
    have e : (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64)) s =
        .ok (Register.MDSCR_EL1.get s.regs) s := rfl
    rw [e] at r5; cases r5
    obtain ⟨rfl, rfl⟩ := pure_inv r6
    exact ⟨by rw [hs.2.2.1]; rfl, hs⟩

theorem tScope_edscrHdeEq {s1 s2 : State} (hs : EdscrHdeEq s1 s2) (h : TScope s1) :
    TScope s2 := by
  refine ⟨walkOff_edscrHdeEq hs h.1, ?_, ?_, ?_⟩
  · exact (runVal_eq_of_edscrHdeIndep
      (EdscrHdeLeaf.ArmFull.Functions.TranslationRegime EL0) hs).symm.trans h.2.1
  · have hreg : s2.regs = Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs :=
      congrArg SequentialState.regs hs.1
    rw [hreg]; exact h.2.2.1
  · exact hs.2.1.symm.trans h.2.2.2

theorem ehT {α : Type} {m : SailM α} (h : EdscrHdeIndepOn WalkOff m) :
    EdscrHdeIndepOn TScope m :=
  ⟨fun s1 s2 a t1 hs => h.run s1 s2 a t1 hs.1⟩

theorem ehBindT {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EdscrHdeIndepOn TScope m) (hk : KeepsScope TScope m)
    (next : ∀ a, EdscrHdeIndepOn TScope (k a)) : EdscrHdeIndepOn TScope (m >>= k) :=
  ehBindOn hm hk next

theorem ehBindWhenT {α β : Type} {m : SailM α} {k : α → SailM β}
    {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (hm : EdscrHdeIndepOn TScope m) (next : ∀ a, reachable a → EdscrHdeIndepOn TScope (k a)) :
    EdscrHdeIndepOn TScope (m >>= k) :=
  ehBindOnWhen project hm next

macro "walk_t_step" : tactic => `(tactic| repeat'
  first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; first
      | exact ehToOn (ehPure _)
      | exact fun hs ran => by cases ran; exact hs)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine ehBindT ?_ ?_ (fun _ => ?_)
      | refine keepsScopeBind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [ite_eq_right Bool.false_ne_true]
      | split)
  | (ev_head dite; split)
  | (ev_head AArch64_S1Translate; first
      | exact ehT (ehS1Translate _ _ _ _)
      | exact keepsT (stageOne_snapshot _ _ _ _ _))
  | (ev_head ArmFull.assert; first
      | exact ehToOn (ehAssert _ _)
      | exact keepsAssertT _ _)
  | (ev_head ArmFull.occLabel; first
      | exact ehToOn (ehOccLabel _)
      | exact keepsT (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact ehToOn (ehUnknownVector _ _)
      | exact keepsT (S1WF.ArmFull.undefined_bitvector_at _ _))
  | (ev_head ArmFull.readReg; first
      | exact ehToOn (congrBankBool _ rfl)
      | exact ehToOn (congrBank64 _ rfl)
      | exact ehToOn (congrBank128 _ rfl)
      | exact ehToOn (congrBank32 _ rfl)
      | exact ehToOn (congrBank2 _ rfl)
      | exact ehToOn (congrBankInt _ rfl)
      | exact ehToOn (congrBankSignal _ rfl)
      | exact keepsReadRegAny _)
  | (ev_head ArmFull.undefined_bool_at; first
      | exact ehToOn (ehUnknownBool _)
      | exact keepsT (S1WF.ArmFull.undefined_bool_at _ _))
  | exact ehToOn (by ev_known_i EdscrHdeLeaf)
  | exact ehToOn (by ev_known_i EdscrHdeLeaf)
  | exact keepsT (by ev_known_i S1WF)
  | (intro x)
  | ev_casesOn
  | ev_cases)

theorem ehFullTranslate (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) :
    EdscrHdeIndepOn TScope (AArch64_FullTranslate va acc aligned) := by
  unfold AArch64_FullTranslate
  refine ehBindT ?_ ?_ (fun _ => ?_)
  · walk_t_step
  · walk_t_step
  refine ehBindWhenT (reachable := fun r => r = .Regime_EL20)
    (fun hs ran => regimeStep acc el hs ran)
    (ehToOn (EdscrHdeLeaf.ArmFull.Functions.TranslationRegime _)) ?_
  rintro r rfl
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  walk_t_step

/-- Bundled `TScope`-scoped single-run congruence + scope preservation. -/
structure EHK {α : Type} (m : SailM α) : Prop where
  indep : EdscrHdeIndepOn TScope m
  ks : KeepsScope TScope m

theorem EHK.pure {α : Type} (a : α) : EHK (Pure.pure a : SailM α) :=
  ⟨ehToOn (ehPure a), fun hs ran => by cases ran; exact hs⟩

theorem EHK.bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : EHK m) (next : ∀ a, EHK (k a)) :
    EHK (m >>= k) :=
  ⟨ehBindT h.indep h.ks (fun a => (next a).indep), keepsScopeBind h.ks (fun a => (next a).ks)⟩

theorem EHK.bindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (h : EHK m) (next : ∀ a, reachable a → EHK (k a)) : EHK (m >>= k) := by
  refine ⟨ehBindWhenT project h.indep (fun a r => (next a r).indep), ?_⟩
  intro s t v hs ran
  obtain ⟨a, mid, r1, r2⟩ := bind_success _ _ ran
  obtain ⟨ra, hm⟩ := project hs r1
  exact (next a ra).ks hm r2

theorem ehkSpeStart : EHK (SPEStartCounter SPECounterPosTranslationLatency) := by
  refine ⟨ehToOn ehSpeStart, ?_⟩
  unfold SPEStartCounter
  exact keepsScopeBind (keepsAssertT _ _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _))

theorem ehkSpeStop : EHK (SPEStopCounter SPECounterPosTranslationLatency) := by
  refine ⟨ehToOn ehSpeStop, ?_⟩
  unfold SPEStopCounter
  exact keepsScopeBind (keepsReadRegAny _) (fun _ => keepsScopeBind (keepsWriteValid _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _)))

macro "ehk_one" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact EHK.pure _)
  | (ev_head SPEStartCounter; exact ehkSpeStart)
  | (ev_head ArmFull.readReg; exact ⟨ehToOn (ehRegRead _ (fun _ _ => rfl)), keepsReadRegAny _⟩)
  | (ev_head start_translation; unfold start_translation
     exact ⟨ehToOn (ehLogEvent _), keepsT (S1WF.ArmFull.Functions.start_translation _)⟩)
  | (ev_head end_translation; unfold end_translation
     exact ⟨ehToOn (ehLogEvent _), keepsT (S1WF.ArmFull.Functions.end_translation _)⟩)
  | (ev_head SPEStopCounter; exact ehkSpeStop)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine EHK.bind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [ite_eq_right Bool.false_ne_true]
      | split)
  | (constructor <;> walk_t_step <;> done)
  | (intro x)
  | ev_casesOn
  | ev_cases)

macro "ehk_step0" : tactic => `(tactic| repeat' ehk_one)

theorem ehkCheckDebug (va : BitVec 64) (acc : AccessDescriptor) (size : Int) :
    EHK (AArch64_CheckDebug va acc size) := by
  unfold AArch64_CheckDebug
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step0
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step0
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step0
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step0
  repeat ev_jp
  refine EHK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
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
  · ehk_step0
  rintro _ rfl
  refine EHK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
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
  · ehk_step0
  rintro _ rfl
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact EHK.pure _

macro "ehk_step" : tactic => `(tactic| repeat'
  first
  | (ev_head AArch64_CheckDebug; exact ehkCheckDebug _ _ _)
  | ehk_one)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.Decode.CacheWalk.stageOne_snapshot,\
    IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot" in
source_footprint_frame ehWalkFullTranslate_snapshot :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) =>
    AArch64_FullTranslate va acc aligned) using walkSnapshot

/-- Single-run `TScope`-scoped register congruence of `AArch64_TranslateAddress` for EL0. -/
theorem translateAddress_edscrHdeIndep (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int) (el : acc.el = EL0) :
    EdscrHdeIndepOn TScope (AArch64_TranslateAddress va acc aligned size) := by
  suffices EHK (AArch64_TranslateAddress va acc aligned size) from this.indep
  unfold AArch64_TranslateAddress
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step
  ev_jp
  rotate_left
  · ehk_step
  refine EHK.bindWhen (reachable := fun r => r = .Regime_EL20)
    (fun hs ran => regimeStep acc el hs ran)
    ⟨ehToOn (EdscrHdeLeaf.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step
  refine EHK.bind
    ⟨ehFullTranslate _ _ _ el, keepsT (ehWalkFullTranslate_snapshot _ _ _)⟩ (fun _ => ?_)
  refine EHK.bind ?_ (fun _ => ?_)
  · ehk_step
  refine EHK.bindWhen (reachable := fun b => b = false) ?_ ?_ ?_
  · intro s t a hs ran
    simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    exact ⟨rfl, hs⟩
  · refine ⟨edscrHdeIndepOn_congr (b := (Pure.pure false : SailM Bool))
      (fun _ _ => tScope_edscrHdeEq) (fun s hs => ?_) (ehToOn (ehPure false)), ?_⟩
    · simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · intro s t a hs ran
      simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at ran
      cases ran
      exact hs
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  ehk_step


theorem ifetchAcc_edscrHdeEq {s1 s2 : State} (hs : EdscrHdeEq s1 s2) :
    ifetchAcc s1 = ifetchAcc s2 :=
  runVal_eq_of_edscrHdeIndep (EdscrHdeLeaf.ArmFull.Functions.CreateAccDescIFetch ()) hs

theorem inScope_edscrHdeEq {s1 s2 : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hs : EdscrHdeEq s1 s2) (hI : InScope s1 va acc c) : InScope s2 va acc c := by
  have hreg : s2.regs = Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs.1
  have hmem : s2.mem = s1.mem := by rw [hs.1]
  have hmemOf : memOf s2 = memOf s1 := by unfold memOf; rw [hmem]
  refine {
    cfg := (cfgAt_edscrHdeEq hs va).symm.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (runVal_eq_of_edscrHdeIndep
      (EdscrHdeLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime acc.acctype) hs).symm.trans hI.s1on
    execEL0 := by rw [hreg]; exact hI.execEL0
    aarch64 := by rw [hreg]; exact hI.aarch64
    aa64el0 := by rw [hreg]; exact hI.aa64el0
    noA32 := by rw [hreg]; exact hI.noA32
    curSS := (runVal_eq_of_edscrHdeIndep
      (EdscrHdeLeaf.ArmFull.Functions.CurrentSecurityState ()) hs).symm.trans hI.curSS
    noSPE := by rw [hreg]; exact hI.noSPE
    debugQuiet := by
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hg, hcond⟩ := hI.debugQuiet.1
        refine ⟨g, (runVal_eq_of_edscrHdeIndep
          (EdscrHdeLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hs).symm.trans hg,
          ?_⟩
        rcases hcond with rfl | hmde
        · exact Or.inl rfl
        · right; rw [hreg]; exact hmde
      · exact (runVal_eq_of_edscrHdeIndep
          (EdscrHdeLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) hs).symm.trans
          hI.debugQuiet.2
    descMem := by
      rw [hmem, hmemOf]; exact hI.descMem
  }

/-- `WalkLeakDeterminedWeak` over `WalkRegsEqHDE` (add-only HDE+STATUS-only `_EDSCR` variant). -/
def WalkLeakDeterminedWeakHDE (Release : State → Prop) : Prop :=
  ∀ {s1 s2 t1 t2 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad1 ad2 : AddressDescriptor},
    Release s1 → Release s2 → acc.el = EL0 →
    WalkRegsEqHDE s1.regs s2.regs → s1.choiceState = s2.choiceState →
    s1.choiceOcc = s2.choiceOcc →
    AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1 →
    AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2 →
    (∀ a ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 a = memOf s2 a) →
      ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        WalkRegsEqHDE t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
        t1.choiceOcc = t2.choiceOcc ∧ (∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa)

/-- Release-controls discharge of `WalkLeakDeterminedWeakHDE`: composes
`walkLeak_of_releaseControls_weak` with `translateAddress_edscrHdeIndep`. -/
theorem walkLeak_of_releaseControls_weakHDE (release : State → Prop)
    (hreg : ∀ s, release s → runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : ∀ s, release s → _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : ∀ s, release s → _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (htlb : ∀ s, release s → Register.__tlb_enabled.get s.regs = false)
    (hrme : ∀ s, release s → featureAt s.regs .FEAT_RME = false) :
    WalkLeakDeterminedWeakHDE release := by
  intro s1 s2 t1 t2 va acc aligned size ad1 ad2 hr1 hr2 hel hw hcs hocc run1 run2 hreads
  let s2' : State := { s2 with regs := Register._EDSCR.set (Register._EDSCR.get s1.regs) s2.regs }
  have hts2 : TScope s2 := ⟨⟨htlb s2 hr2, hrme s2 hr2⟩, hreg s2 hr2, hmde s2 hr2, hhde s2 hr2⟩
  have heh : EdscrHdeEq s2 s2' := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [s2', Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ↓reduceIte]
    · simp only [s2', Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ↓reduceIte]
      exact hw.2.1.symm
    · simp only [s2', Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ↓reduceIte]
      exact hw.2.2.symm
  obtain ⟨t2', run2', ht2eh⟩ :=
    (translateAddress_edscrHdeIndep va acc aligned size hel).run s2 s2' ad2 t2 hts2 heh run2
  have hts1 : TScope s1 := ⟨⟨htlb s1 hr1, hrme s1 hr1⟩, hreg s1 hr1, hmde s1 hr1, hhde s1 hr1⟩
  have hts2' : TScope s2' := tScope_transfer hw.1 hts1
  have hWL := walkLeak_of_releaseControls_weak TScope
    (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
  have hreads' : ∀ a ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 a = memOf s2' a := hreads
  obtain ⟨had, hev, hwt, htc, hto, htm⟩ :=
    hWL s1 s2' va acc aligned size ad1 ad2 t1 t2'
      hts1 hts1.1.1 hts1.1.2 hel hw.1 hcs hocc run1 run2' hreads'
  have hev2 : eventDelta s2' t2' = eventDelta s2 t2 := by
    have he1 : t2'.events = t2.events := by rw [ht2eh.1]
    have he0 : s2'.events = s2.events := rfl
    simp [eventDelta, he1, he0]
  refine ⟨had, by rw [hev, hev2], ?_, by rw [htc, ht2eh.1], by rw [hto, ht2eh.1],
    fun pa hp => (htm pa hp).trans (by unfold memOf; rw [ht2eh.1])⟩
  have hset : Register._EDSCR.set (Register._EDSCR.get t1.regs) t2.regs = t2'.regs := by
    have ht2e : Register._EDSCR.get t1.regs = Register._EDSCR.get t2'.regs := hwt.b32 ._EDSCR rfl
    rw [ht2eh.1, ht2e]
  exact ⟨by rw [hset]; exact hwt,
    (congrArg _get_EDSCR_Type_HDE (hwt.b32 ._EDSCR rfl)).trans ht2eh.2.1.symm,
    (congrArg edscrNonHalted (hwt.b32 ._EDSCR rfl)).trans ht2eh.2.2.symm⟩

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
