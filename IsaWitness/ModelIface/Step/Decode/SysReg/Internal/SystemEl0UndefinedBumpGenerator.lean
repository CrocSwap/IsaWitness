/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedGeneratorExt2

variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
noncomputable section
public section
open Lean Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.SystemEl0Undefined

@[expose] def SameRMT (s' s : State) : Prop :=
  s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags

theorem SameRMT.refl (s : State) : SameRMT s s := ⟨rfl, rfl, rfl⟩

theorem SameRMT.trans {a b c : State} (h1 : SameRMT a b) (h2 : SameRMT b c) :
    SameRMT a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem sameRMT_bump (id : Nat) (s : State) : SameRMT (bumpState id s) s :=
  ⟨rfl, rfl, rfl⟩

@[expose] def PureRMT {α : Type} (m : SailM α) (s : State) : Prop :=
  ∃ v s', m s = .ok v s' ∧ SameRMT s' s

@[expose] def UndefRMT {α : Type} (m : SailM α) (s : State) : Prop :=
  ∃ s', m s = .error (.User (.Error_Undefined ())) s' ∧ SameRMT s' s

theorem pureRMT_pure {α : Type} (a : α) (s : State) : PureRMT (pure a) s :=
  ⟨a, s, rfl, SameRMT.refl s⟩

theorem pureRMT_readReg {α : Type} (r : RegisterRef Regs α) (s : State) :
    PureRMT (readReg r) s :=
  ⟨r.get s.regs, s, rfl, SameRMT.refl s⟩

theorem pureRMT_occLabel (id : Nat) (s : State) :
    PureRMT (PreSail.occLabel id) s :=
  ⟨nextLabel id s, bumpState id s, occLabel_run id s, sameRMT_bump id s⟩

theorem pureRMT_undef_bv (l : ChoiceLabel) (n : Nat) (s : State) :
    PureRMT (PreSail.undefined_bitvector_at l n) s := by
  simp only [PureRMT, PreSail.undefined_bitvector_at, PreSail.chooseAt, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact ⟨_, s, rfl, SameRMT.refl s⟩

theorem pureRMT_bind {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    (hm : PureRMT m s) (hk : ∀ v s', SameRMT s' s → PureRMT (k v) s') :
    PureRMT (m >>= k) s := by
  obtain ⟨v, s1, h1, hs1⟩ := hm
  obtain ⟨w, s2, h2, hs2⟩ := hk v s1 hs1
  exact ⟨w, s2, by simp only [bind, EStateM.bind, h1, h2], hs2.trans hs1⟩

theorem pureRMT_ite {α : Type} (c : Prop) [Decidable c] {a b : SailM α} {s : State}
    (ha : PureRMT a s) (hb : PureRMT b s) : PureRMT (if c then a else b) s := by
  split
  · exact ha
  · exact hb

theorem undefRMT_throw {α : Type} (s : State) :
    UndefRMT (ArmFull.sailThrow (.Error_Undefined ()) : SailM α) s :=
  ⟨s, rfl, SameRMT.refl s⟩

theorem undefRMT_bind {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    (hm : PureRMT m s) (hk : ∀ v s', SameRMT s' s → UndefRMT (k v) s') :
    UndefRMT (m >>= k) s := by
  obtain ⟨v, s1, h1, hs1⟩ := hm
  obtain ⟨s2, h2, hs2⟩ := hk v s1 hs1
  exact ⟨s2, by simp only [bind, EStateM.bind, h1, h2], hs2.trans hs1⟩

theorem undefRMT_bind_pstate {β : Type} {k : ProcState → SailM β} {s : State}
    (hk : UndefRMT (k s.regs.PSTATE) s) :
    UndefRMT (readReg Register.PSTATE >>= k) s :=
  hk

theorem undefRMT_bind_feature {β : Type} (f : Feature) {k : Bool → SailM β} {s : State}
    (hk : UndefRMT (k (featureAt s.regs f)) s) :
    UndefRMT (IsFeatureImplemented f >>= k) s := by
  obtain ⟨s', h', hrmt⟩ := hk
  exact ⟨s', by rw [Regime.bind_okS (feature_run f s)]; exact h', hrmt⟩

theorem undefRMT_ite {α : Type} (c : Prop) [Decidable c] {a b : SailM α} {s : State}
    (ha : UndefRMT a s) (hb : UndefRMT b s) : UndefRMT (if c then a else b) s := by
  split
  · exact ha
  · exact hb

theorem pureRMT_feature (f : Feature) (s : State) :
    PureRMT (IsFeatureImplemented f) s :=
  ⟨featureAt s.regs f, s, feature_run f s, SameRMT.refl s⟩

theorem pureRMT_haveEL (e : BitVec 2) (s : State) :
    PureRMT (HaveEL e) s :=
  ⟨haveEL s.regs e, s, Regime.haveEL_run e s, SameRMT.refl s⟩

theorem pureRMT_haveAArch32EL (e : BitVec 2) (s : State) :
    PureRMT (HaveAArch32EL e) s :=
  ⟨haveAArch32EL s.regs e, s, Regime.haveAArch32EL_run e s, SameRMT.refl s⟩

theorem pureRMT_edscr (s : State) : PureRMT (EDSCR_read ()) s :=
  ⟨edscrB s.regs, s, edscr_read_run s, SameRMT.refl s⟩

theorem pureRMT_halted (s : State) : PureRMT (Halted ()) s := by
  have h := haltedBind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_secureOnly (s : State) : PureRMT (SecureOnlyImplementation ()) s := by
  unfold SecureOnlyImplementation __IMPDEF_boolean
  exact ⟨true, s, Regime.secureOnly_run s, SameRMT.refl s⟩

private theorem isSecureBelowEL3_rmt (s : State) :
    SameRMT (Regime.isSecureBelowEL3 s).2 s := by
  unfold Regime.isSecureBelowEL3
  split
  · exact sameRMT_bump 490 s
  · split <;> exact SameRMT.refl s

private theorem ite_snd_rmt {α : Type} (c : Bool) (a b : α × State) (s : State)
    (ha : SameRMT a.2 s) (hb : SameRMT b.2 s) : SameRMT (if c then a else b).2 s := by
  cases c <;> assumption

private theorem elK_rmt (el : BitVec 2) (sec : Bool) (s : State) :
    SameRMT (Regime.elK el sec s).2 s := by
  unfold Regime.elK
  exact ite_snd_rmt _ _ _ s (SameRMT.refl s)
    (ite_snd_rmt _ _ _ s (SameRMT.refl s)
      (ite_snd_rmt _ _ _ s (SameRMT.refl s)
        (ite_snd_rmt _ _ _ s ((sameRMT_bump 8 _).trans (sameRMT_bump 8 s)) (sameRMT_bump 8 s))))

private theorem elUsing_rmt (el : BitVec 2) (s : State) :
    SameRMT (Regime.elUsing el s).2 s := by
  unfold Regime.elUsing
  exact (elK_rmt _ _ _).trans ((sameRMT_bump 488 _).trans
    ((sameRMT_bump 487 _).trans (isSecureBelowEL3_rmt s)))

private theorem isSecureEL2Enabled_rmt (s : State) :
    SameRMT (Regime.isSecureEL2Enabled s).2 s := by
  unfold Regime.isSecureEL2Enabled
  split
  · split
    · exact elUsing_rmt EL3 s
    · exact SameRMT.refl s
  · exact SameRMT.refl s

private theorem el2Enabled_rmt (s : State) :
    SameRMT (Regime.el2Enabled s).2 s := by
  unfold Regime.el2Enabled
  split
  · split
    · exact SameRMT.refl s
    · split
      · exact sameRMT_bump 490 s
      · exact (isSecureEL2Enabled_rmt _).trans (sameRMT_bump 490 s)
  · exact SameRMT.refl s

theorem pureRMT_el2Enabled (s : State) : PureRMT (EL2Enabled ()) s :=
  ⟨(Regime.el2Enabled s).1, (Regime.el2Enabled s).2,
    Regime.el2Enabled_run s, el2Enabled_rmt s⟩

theorem pureRMT_elUsing (el : BitVec 2) (hne : el ≠ 0#2) (s : State) :
    PureRMT (ELUsingAArch32 el) s :=
  ⟨(Regime.elUsing el s).1, (Regime.elUsing el s).2,
    Regime.elUsing_run el s hne, elUsing_rmt el s⟩

theorem pureRMT_mpam3 (s : State) : PureRMT (MPAM3_EL3_read ()) s := by
  have h := mpam3ReadBind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_mpam1 (s : State) : PureRMT (MPAM1_EL1_read ()) s := by
  have h := mpam1ReadBind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_sder32 (s : State) : PureRMT (SDER32_EL3_read ()) s := by
  have h := sder32ReadBind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_spm3 (s : State) :
    PureRMT (__get_selected_SPMACCESSR_EL3_field ()) s := by
  have h := spmaccessrEl3Bind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_spm2 (s : State) :
    PureRMT (__get_selected_SPMACCESSR_EL2_field ()) s := by
  have h := spmaccessrEl2Bind (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

theorem pureRMT_isHighestEL (e : BitVec 2) (s : State) :
    PureRMT (IsHighestEL e) s := by
  have h := isHighestELBind e (fun b => pure b) s
  simp only [bind_pure] at h
  exact ⟨_, s, h, SameRMT.refl s⟩

private theorem pureRMT_dbgOsdlr (s : State) : PureRMT (DBGOSDLR_read ()) s := by
  unfold DBGOSDLR_read
  exact pureRMT_bind (pureRMT_readReg _ _) fun _ s1 _ =>
    pureRMT_bind (pureRMT_readReg _ s1) fun _ s2 _ => pureRMT_pure _ s2

private theorem pureRMT_dbgPrcr (s : State) : PureRMT (DBGPRCR_read ()) s := by
  unfold DBGPRCR_read
  exact pureRMT_bind (pureRMT_readReg _ _) fun _ s1 _ =>
    pureRMT_bind (pureRMT_readReg _ s1) fun _ s2 _ => pureRMT_pure _ s2

theorem pureRMT_doubleLock (s : State) : PureRMT (DoubleLockStatus ()) s := by
  unfold DoubleLockStatus HaveDoubleLock
  dsimp only
  refine pureRMT_bind (pureRMT_feature _ s) fun _ s1 _ => pureRMT_ite _ (pureRMT_pure _ s1) ?_
  refine pureRMT_bind (pureRMT_elUsing EL1 (by decide) s1) fun _ s2 _ => pureRMT_ite _ ?_ ?_
  · refine pureRMT_bind (pureRMT_dbgOsdlr s2) fun _ s3 _ =>
      pureRMT_bind (pureRMT_pure _ s3) fun _ s4 _ =>
      pureRMT_ite _
        (pureRMT_bind (pureRMT_bind (pureRMT_dbgPrcr s4) fun _ s5 _ => pureRMT_pure _ s5)
          fun _ s5 _ => pureRMT_ite _
            (pureRMT_bind (pureRMT_halted s5) fun _ s6 _ => pureRMT_pure _ s6) (pureRMT_pure _ s5))
        (pureRMT_bind (pureRMT_pure _ s4) fun _ s5 _ => pureRMT_ite _
          (pureRMT_bind (pureRMT_halted s5) fun _ s6 _ => pureRMT_pure _ s6) (pureRMT_pure _ s5))
  · refine pureRMT_bind (pureRMT_readReg _ s2) fun _ s3 _ =>
      pureRMT_bind (pureRMT_pure _ s3) fun _ s4 _ =>
      pureRMT_ite _
        (pureRMT_bind (pureRMT_bind (pureRMT_readReg _ s4) fun _ s5 _ => pureRMT_pure _ s5)
          fun _ s5 _ => pureRMT_ite _
            (pureRMT_bind (pureRMT_halted s5) fun _ s6 _ => pureRMT_pure _ s6) (pureRMT_pure _ s5))
        (pureRMT_bind (pureRMT_pure _ s4) fun _ s5 _ => pureRMT_ite _
          (pureRMT_bind (pureRMT_halted s5) fun _ s6 _ => pureRMT_pure _ s6) (pureRMT_pure _ s5))

theorem pureRMT_extInvDbg (s : State) : PureRMT (ExternalInvasiveDebugEnabled ()) s := by
  unfold ExternalInvasiveDebugEnabled
  exact pureRMT_bind (pureRMT_readReg _ _) fun _ _ _ => pureRMT_pure _ _

theorem pureRMT_extSecInvDbg (s : State) :
    PureRMT (ExternalSecureInvasiveDebugEnabled ()) s := by
  unfold ExternalSecureInvasiveDebugEnabled
  refine pureRMT_bind ?_ fun _ s1 _ => pureRMT_ite _ (pureRMT_pure _ s1) ?_
  · refine pureRMT_bind (pureRMT_haveEL EL3 s) fun _ s1 _ =>
      pureRMT_bind (pureRMT_pure _ s1) fun _ s2 _ => pureRMT_ite _
        (pureRMT_bind (pureRMT_secureOnly s2) fun _ s3 _ => pureRMT_pure _ s3)
        (pureRMT_pure _ s2)
  · refine pureRMT_bind (pureRMT_extInvDbg s1) fun _ s2 _ => pureRMT_ite _
      (pureRMT_bind (pureRMT_readReg _ s2) fun _ s3 _ => pureRMT_pure _ s3)
      (pureRMT_pure _ s2)

theorem pureRMT_extRealmInvDbg (s : State) :
    PureRMT (ExternalRealmInvasiveDebugEnabled ()) s := by
  unfold ExternalRealmInvasiveDebugEnabled HaveRME
  repeat first
    | exact pureRMT_pure _ _
    | exact pureRMT_readReg _ _
    | exact pureRMT_feature _ _
    | exact pureRMT_extInvDbg _
    | intro _ _ _
    | apply pureRMT_bind
    | (apply pureRMT_ite)

theorem pureRMT_extRootInvDbg (s : State) :
    PureRMT (ExternalRootInvasiveDebugEnabled ()) s := by
  unfold ExternalRootInvasiveDebugEnabled HaveRME HaveSecureEL2Ext
  repeat first
    | exact pureRMT_pure _ _
    | exact pureRMT_readReg _ _
    | exact pureRMT_feature _ _
    | exact pureRMT_extInvDbg _
    | exact pureRMT_extSecInvDbg _
    | exact pureRMT_extRealmInvDbg _
    | intro _ _ _
    | apply pureRMT_bind
    | (apply pureRMT_ite)

private theorem bind_ok_sailME {α β γ : Type} {m : SailME γ α} {k : α → SailME γ β}
    {v : α} {s s1 : State} (hm : m s = .ok (.ok v) s1) :
    (m >>= k) s = k v s1 := by
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind, hm]

private theorem lift_ok_sailME {α γ : Type} {m : SailM α} {v : α} {s s1 : State}
    (hm : m s = .ok v s1) :
    (liftM m : SailME γ α) s = .ok (.ok v) s1 := by
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map,
    EStateM.map, hm]

private theorem run_sailME_ok_rmt {α : Type} {m : SailME α α} {s : State}
    (h : ∃ v t, (m : SailM (Except (Error exception ⊕ α) α)) s = .ok (Except.ok v) t ∧
      SameRMT t s) :
    PureRMT (SailME.run m) s := by
  obtain ⟨v, t, hok, hrmt⟩ := h
  refine ⟨v, t, ?_, hrmt⟩
  unfold SailME.run PreSail.PreSailME.run
  exact Regime.bind_okS hok

theorem pureRMT_securityStateAtEL0 (s : State) (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (SecurityStateAtEL EL0) s := by
  let s1 := bumpState 503 s
  have h1 : SameRMT s1 s := sameRMT_bump 503 s
  have hrme1 : HaveRME () s1 = .ok false s1 := by
    unfold HaveRME; rw [feature_run, h1.1, hrme]
  have hel3 : HaveEL EL3 s1 = .ok (haveEL s.regs EL3) s1 := by
    rw [Regime.haveEL_run, h1.1]
  have hsec : SecureOnlyImplementation () s1 = .ok true s1 := by
    unfold SecureOnlyImplementation __IMPDEF_boolean; exact Regime.secureOnly_run s1
  have ha32 : ELUsingAArch32 EL3 s1 = .ok (Regime.elUsing EL3 s1).1 (Regime.elUsing EL3 s1).2 :=
    Regime.elUsing_run EL3 s1 Regime.el3_ne
  have hstep0 : ((do let l ← liftM (occLabel 503); liftM (undefined_bitvector_at l 2) :
      SailME SecurityState (BitVec 2)) : SailM _) s =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2)
        (ChoiceLabel.occ 503 (s.choiceOcc.getD 503 0)) s.choiceState)) s1 := rfl
  unfold SecurityStateAtEL
  apply run_sailME_ok_rmt
  rw [bind_ok_sailME hstep0, bind_ok_sailME (lift_ok_sailME hrme1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_sailME (lift_ok_sailME hel3)]
  cases haveEL s.regs EL3
  · simp only [Bool.not_false, ↓reduceIte]
    rw [bind_ok_sailME (lift_ok_sailME hsec)]
    exact ⟨_, s1, rfl, h1⟩
  · have h3 : (EL0 == EL3) = false := rfl
    have h2 : (EL0 != EL2) = true := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, h2]
    rw [bind_ok_sailME (show ((pure true : SailME SecurityState Bool) : SailM _) s1 =
      .ok (.ok true) s1 from rfl)]
    rw [bind_ok_sailME (lift_ok_sailME (show ArmFull.assert true
      "sail-inputs/03-v8_base.sail:4136.39-4136.40" s1 = .ok () s1 from rfl))]
    rw [bind_ok_sailME (lift_ok_sailME ha32)]
    let s2 := (Regime.elUsing EL3 s1).2
    have h2' : SameRMT s2 s := (elUsing_rmt EL3 s1).trans h1
    cases (Regime.elUsing EL3 s1).1
    · simp only [Bool.not_false, ↓reduceIte]
      rw [bind_ok_sailME (lift_ok_sailME (show (readReg Register.SCR_EL3 : SailM (BitVec 64)) s2 =
        .ok _ s2 from rfl))]
      exact ⟨_, s2, rfl, h2'⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [bind_ok_sailME (lift_ok_sailME (show (readReg Register.SCR : SailM (BitVec 32)) s2 =
        .ok _ s2 from rfl))]
      exact ⟨_, s2, rfl, h2'⟩

theorem pureRMT_currentSecurityState (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (CurrentSecurityState ()) s := by
  obtain ⟨v, s', hs', hrmt⟩ := pureRMT_securityStateAtEL0 s hrme
  refine ⟨v, s', ?_, hrmt⟩
  unfold CurrentSecurityState
  change SecurityStateAtEL s.regs.PSTATE.EL s = .ok v s'
  rwa [h0]

theorem pureRMT_isCurrentSecurityState (ss : SecurityState) (s : State)
    (h0 : s.regs.PSTATE.EL = 0#2) (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (IsCurrentSecurityState ss) s := by
  unfold IsCurrentSecurityState
  exact pureRMT_bind (pureRMT_currentSecurityState s h0 hrme) fun _ s1 _ => pureRMT_pure _ s1

theorem pureRMT_haltingAllowed (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (HaltingAllowed ()) s := by
  unfold HaltingAllowed
  refine pureRMT_bind (pureRMT_bind (pureRMT_halted s) fun b s1 hs1 =>
    pureRMT_ite _ (pureRMT_pure true s1) (pureRMT_doubleLock s1)) fun b s1 hs1 => ?_
  refine pureRMT_ite _ (pureRMT_pure false s1) ?_
  have h0' : s1.regs.PSTATE.EL = 0#2 := hs1.1.symm ▸ h0
  have hrme' : featureAt s1.regs .FEAT_RME = false := hs1.1.symm ▸ hrme
  refine pureRMT_bind (pureRMT_currentSecurityState s1 h0' hrme') fun ss s2 hs2 => ?_
  cases ss
  · exact pureRMT_extInvDbg s2
  · exact pureRMT_extRootInvDbg s2
  · exact pureRMT_extRealmInvDbg s2
  · exact pureRMT_extSecInvDbg s2

theorem pureRMT_icc_sre (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (ICC_SRE_EL1_read ()) s := by
  unfold ICC_SRE_EL1_read undefined_ICC_SRE_EL1_Type
  refine pureRMT_bind (pureRMT_bind (pureRMT_occLabel 2386 s) fun l s1 _ =>
    pureRMT_undef_bv (l.child 0) 64 s1) fun _ s1 hs1 => ?_
  refine pureRMT_bind (pureRMT_bind (pureRMT_elUsing EL3 Regime.el3_ne s1) fun _ s2 hs2 =>
    pureRMT_ite _ (pureRMT_bind (pureRMT_currentSecurityState s2
      ((hs2.trans hs1).1.symm ▸ h0) ((hs2.trans hs1).1.symm ▸ hrme)) fun _ s3 _ =>
      pureRMT_pure _ s3) (pureRMT_pure false s2)) fun _ s2 _ =>
    pureRMT_ite _ (pureRMT_readReg _ s2) (pureRMT_readReg _ s2)

theorem pureRMT_icc_ctlr (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (ICC_CTLR_EL1_read ()) s := by
  unfold ICC_CTLR_EL1_read undefined_ICC_CTLR_EL1_Type
  refine pureRMT_bind (pureRMT_bind (pureRMT_occLabel 2384 s) fun l s1 _ =>
    pureRMT_undef_bv (l.child 0) 64 s1) fun _ s1 hs1 => ?_
  refine pureRMT_bind (pureRMT_bind (pureRMT_elUsing EL3 Regime.el3_ne s1) fun _ s2 hs2 =>
    pureRMT_ite _ (pureRMT_bind (pureRMT_currentSecurityState s2
      ((hs2.trans hs1).1.symm ▸ h0) ((hs2.trans hs1).1.symm ▸ hrme)) fun _ s3 _ =>
      pureRMT_pure _ s3) (pureRMT_pure false s2)) fun _ s2 _ =>
    pureRMT_ite _ (pureRMT_readReg _ s2) (pureRMT_readReg _ s2)

theorem pureRMT_icc_igrpen1 (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (ICC_IGRPEN1_EL1_read ()) s := by
  unfold ICC_IGRPEN1_EL1_read undefined_ICC_IGRPEN1_EL1_Type
  refine pureRMT_bind (pureRMT_bind (pureRMT_occLabel 2385 s) fun l s1 _ =>
    pureRMT_undef_bv (l.child 0) 64 s1) fun _ s1 hs1 => ?_
  refine pureRMT_bind (pureRMT_bind (pureRMT_elUsing EL3 Regime.el3_ne s1) fun _ s2 hs2 =>
    pureRMT_ite _ (pureRMT_bind (pureRMT_currentSecurityState s2
      ((hs2.trans hs1).1.symm ▸ h0) ((hs2.trans hs1).1.symm ▸ hrme)) fun _ s3 _ =>
      pureRMT_pure _ s3) (pureRMT_pure false s2)) fun _ s2 _ =>
    pureRMT_ite _ (pureRMT_readReg _ s2) (pureRMT_readReg _ s2)

theorem pureRMT_icc_bpr1 (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    PureRMT (ICC_BPR1_EL1_read ()) s := by
  unfold ICC_BPR1_EL1_read undefined_ICC_BPR1_EL1_Type
  refine pureRMT_bind (pureRMT_bind (pureRMT_occLabel 2383 s) fun l s1 _ =>
    pureRMT_undef_bv (l.child 0) 64 s1) fun _ s1 hs1 => ?_
  refine pureRMT_bind (pureRMT_bind (pureRMT_elUsing EL3 Regime.el3_ne s1) fun _ s2 hs2 =>
    pureRMT_ite _ (pureRMT_bind (pureRMT_currentSecurityState s2
      ((hs2.trans hs1).1.symm ▸ h0) ((hs2.trans hs1).1.symm ▸ hrme)) fun _ s3 _ =>
      pureRMT_pure _ s3) (pureRMT_pure false s2)) fun _ s2 _ =>
    pureRMT_ite _ (pureRMT_readReg _ s2) (pureRMT_readReg _ s2)

theorem pureRMT_dbg_guard (n : Int) (reg : RegisterRef Regs Int) (s : State)
    (hdbg89 : featureAt s.regs .FEAT_Debugv8p9 = false) :
    PureRMT (do
      let w__6 ← IsFeatureImplemented .FEAT_Debugv8p9
      let __do_lift ← pure !w__6
      if __do_lift = true then do
        let __do_lift ← do let w__7 ← readReg reg; pure (n ≥b w__7)
        if __do_lift = true then pure true
        else do
          let __do_lift ← IsFeatureImplemented .FEAT_Debugv8p9
          if __do_lift = true then do
            let w__10 ← EffectiveMDSELR_EL1_BANK ()
            let w__11 ← readReg reg
            pure (n + ↑w__10.toNat * 16 ≥b w__11)
          else pure false
      else do
        let __do_lift ← pure false
        if __do_lift = true then pure true
        else do
          let __do_lift ← IsFeatureImplemented .FEAT_Debugv8p9
          if __do_lift = true then do
            let w__10 ← EffectiveMDSELR_EL1_BANK ()
            let w__11 ← readReg reg
            pure (n + ↑w__10.toNat * 16 ≥b w__11)
          else pure false) s := by
  have hrb {α β : Type} (r : RegisterRef Regs α) (k : α → SailM β) :
      (readReg r >>= k) s = k (r.get s.regs) s := rfl
  simp only [PureRMT, pure_bind_at, hrb, Regime.bind_okS (feature_run .FEAT_Debugv8p9 s), hdbg89,
    Bool.not_false, ↓reduceIte]
  cases (n ≥b reg.get s.regs)
  · simp only [Bool.false_eq_true, ↓reduceIte, Regime.bind_okS (feature_run .FEAT_Debugv8p9 s),
      hdbg89]
    exact ⟨_, s, rfl, SameRMT.refl s⟩
  · simp only [↓reduceIte]
    exact ⟨_, s, rfl, SameRMT.refl s⟩

/-- Generator for occLabel-bumping EL0-Undefined handlers (no FEAT_RME needed). -/
elab "#system_el0_undefined_bump " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 250000 in
    theorem $name (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
        (atEl0 : s.regs.PSTATE.EL = 0#2) :
        ∃ s', $handler el op0 op1 crn op2 crm t s = .error (.User (.Error_Undefined ())) s' ∧
          s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags := by
      change UndefRMT ($handler el op0 op1 crn op2 crm t) s
      unfold $handler
      repeat first
        | exact undefRMT_throw _
        | exact pureRMT_pure _ _
        | exact pureRMT_readReg _ _
        | exact pureRMT_feature _ _
        | exact pureRMT_haveEL _ _
        | exact pureRMT_haveAArch32EL _ _
        | exact pureRMT_edscr _
        | exact pureRMT_halted _
        | exact pureRMT_el2Enabled _
        | exact pureRMT_elUsing EL1 (by decide) _
        | exact pureRMT_elUsing EL2 (by decide) _
        | exact pureRMT_elUsing EL3 Regime.el3_ne _
        | exact pureRMT_mpam3 _
        | exact pureRMT_mpam1 _
        | exact pureRMT_sder32 _
        | exact pureRMT_spm3 _
        | exact pureRMT_spm2 _
        | exact pureRMT_isHighestEL _ _
        | (apply undefRMT_bind_pstate; simp only [atEl0,
            show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte])
        | intro _ _ _
        | apply undefRMT_bind
        | apply pureRMT_bind
        | apply undefRMT_ite
        | apply pureRMT_ite))

/-- Generator for occLabel-bumping EL0-Undefined handlers needing FEAT_RME = false. -/
elab "#system_el0_undefined_bump_rme " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 250000 in
    theorem $name (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
        (atEl0 : s.regs.PSTATE.EL = 0#2) (hrme : featureAt s.regs .FEAT_RME = false) :
        ∃ s', $handler el op0 op1 crn op2 crm t s = .error (.User (.Error_Undefined ())) s' ∧
          s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags := by
      change UndefRMT ($handler el op0 op1 crn op2 crm t) s
      unfold $handler
      repeat first
        | exact undefRMT_throw _
        | exact pureRMT_pure _ _
        | exact pureRMT_readReg _ _
        | exact pureRMT_feature _ _
        | exact pureRMT_haveEL _ _
        | exact pureRMT_haveAArch32EL _ _
        | exact pureRMT_edscr _
        | exact pureRMT_halted _
        | exact pureRMT_el2Enabled _
        | exact pureRMT_elUsing EL1 (by decide) _
        | exact pureRMT_elUsing EL2 (by decide) _
        | exact pureRMT_elUsing EL3 Regime.el3_ne _
        | exact pureRMT_mpam3 _
        | exact pureRMT_mpam1 _
        | exact pureRMT_sder32 _
        | exact pureRMT_spm3 _
        | exact pureRMT_spm2 _
        | exact pureRMT_isHighestEL _ _
        | (apply pureRMT_haltingAllowed <;> first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_isCurrentSecurityState <;> first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_icc_sre <;> first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_icc_ctlr <;> first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_icc_igrpen1 <;> first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_icc_bpr1 <;> first | assumption | (simp_all [SameRMT]))
        | (apply undefRMT_bind_pstate; simp only [atEl0,
            show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte])
        | intro _ _ _
        | apply undefRMT_bind
        | apply pureRMT_bind
        | apply undefRMT_ite
        | apply pureRMT_ite))

/-- Generator for DBG* EL0-Undefined handlers (FEAT_RME = false, FEAT_Debugv8p9 = false). -/
elab "#system_el0_undefined_bump_dbg " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 250000 in
    theorem $name (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
        (atEl0 : s.regs.PSTATE.EL = 0#2) (hrme : featureAt s.regs .FEAT_RME = false)
        (hdbg89 : featureAt s.regs .FEAT_Debugv8p9 = false) :
        ∃ s', $handler el op0 op1 crn op2 crm t s = .error (.User (.Error_Undefined ())) s' ∧
          s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags := by
      change UndefRMT ($handler el op0 op1 crn op2 crm t) s
      unfold $handler
      repeat first
        | exact undefRMT_throw _
        | exact pureRMT_pure _ _
        | exact pureRMT_readReg _ _
        | exact pureRMT_feature _ _
        | exact pureRMT_haveEL _ _
        | exact pureRMT_haveAArch32EL _ _
        | exact pureRMT_edscr _
        | exact pureRMT_halted _
        | exact pureRMT_el2Enabled _
        | exact pureRMT_elUsing EL1 (by decide) _
        | exact pureRMT_elUsing EL2 (by decide) _
        | exact pureRMT_elUsing EL3 Regime.el3_ne _
        | (apply pureRMT_dbg_guard; first | assumption | (simp_all [SameRMT]))
        | (apply pureRMT_haltingAllowed <;> first | assumption | (simp_all [SameRMT]))
        | (apply undefRMT_bind_pstate; simp only [atEl0,
            show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte])
        | intro _ _ _
        | apply undefRMT_bind
        | apply pureRMT_bind
        | apply undefRMT_ite
        | apply pureRMT_ite))

end IsaWitness.Std.UserView.Decode.SystemEl0Undefined
end
