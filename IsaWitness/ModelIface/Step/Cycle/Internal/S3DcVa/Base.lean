/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.DebugOff
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Trap
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- From `Pre`, every result of `m` satisfies `StepOK Is Iw E`. -/
def G (Pre Is Iw E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, Pre s → StepOK Is Iw E (m s)

/-- `StepOK` for an early-return (`SailME`) block. -/
def StepOKE {ε α : Type} (Is Iw E : State → Prop) :
    EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ ε) α) → Prop
  | .ok (.error (.inl (.User e))) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Iw t)
  | .ok (.error (.inl _)) _ => False
  | .ok (.error (.inr _)) t => Is t
  | .ok (.ok _) t => Is t
  | .error (.User e) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

/-- `G` for an early-return (`SailME`) block. -/
def GE (Pre Is Iw E : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s, Pre s → StepOKE Is Iw E (ExceptT.run m s)

private theorem edeccr_read_run (t : State) :
    EDECCR_read () t = .ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t := rfl

/-- Pure-read (or cache-op event-appending) preservation of `ExecInvW W sX`. -/
def Ps (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

theorem sI_same_regs {W : Footprint} {sX : State} (s u : State)
    (hr : u.regs = s.regs) (hTIu : Cycle.TakenInv sX u)
    (h : ExecInvW W sX s) : ExecInvW W sX u := by
  obtain ⟨⟨⟨hCER, hEF, hKmc, hIT, hCfg, hTI⟩, hAgree⟩, hRes⟩ := h
  have hUserU : Debug.UserCtx u :=
    ⟨by rw [hr]; exact hCER.1.user.el0, by rw [hr]; exact hCER.1.user.aarch64,
     by rw [hr]; exact hCER.1.user.noAArch32Above,
     by rw [hr]; exact hCER.1.user.securityEncoding,
     by rw [hr]; exact hCER.1.user.aa64el0, by rw [hr]; exact hCER.1.user.pmuCounters⟩
  have hNSU : NonSecureCycle u.regs := by rw [hr]; exact hCER.2
  have hKmcU : KernelMaintainedCfg u.regs := by rw [hr]; exact hKmc
  have hSRu : CycleExecReady u :=
    ⟨{ off := ⟨by rw [hr]; exact hCER.1.off.mdscr,
        by
          obtain ⟨w, hedscr, hde, tda, st⟩ := hCER.1.off.noHalt.edscr
          obtain ⟨t0, h0, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
          rw [Exception.edscr_read_run s] at h0
          have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj h0).1
          obtain ⟨t1, h1, _⟩ := hCER.1.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
          rw [edeccr_read_run s] at h1
          have hze : Sail.BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
              (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) = 0#32 :=
            (EStateM.Result.ok.inj h1).1
          exact ⟨⟨w, fun t hs =>
              ⟨t, by rw [Exception.edscr_read_run t, hs.1, hr, hw], rfl, rfl, rfl, rfl⟩,
              hde, tda, st⟩,
            fun t hs => ⟨t, by rw [edeccr_read_run t, hs.1, hr, hze], rfl, rfl, rfl, rfl⟩,
            by rw [hr]; exact hCER.1.off.noHalt.edecr⟩,
        speOff_of_regs hUserU hNSU hKmcU,
        by rw [hr]; exact hCER.1.off.speIdle,
        brbeOff_of_regs hUserU hNSU hKmcU⟩,
       user := hUserU,
       cycle := by rw [hr]; exact hCER.1.cycle,
       btt := by rw [hr]; exact hCER.1.btt },
     hNSU⟩
  have hCfgU : ∀ va, Translate.cfgAt u va = Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s.regs u.regs := by
      intro l _; rw [hr]; exact UserView.LocAlg.copy_self l s.regs
    exact (ArchFacts.cfgAtControlLocal s u va hag).trans (hCfg va)
  exact ⟨⟨⟨hSRu, by rw [hr]; exact hEF, by rw [hr]; exact hKmc, by rw [hr]; exact hIT,
    hCfgU, hTIu⟩, by rw [hr]; exact hAgree⟩, by rw [hr]; exact hRes⟩

theorem sI_same {W : Footprint} {sX : State} (s u : State)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags)
    (h : ExecInvW W sX s) : ExecInvW W sX u := by
  have hTIu : Cycle.TakenInv sX u := by
    obtain ⟨h1, h2, h3, h4⟩ := h.1.1.2.2.2.2.2
    exact ⟨ht.trans h1, fun a ha => h2 a (hm ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hm]; exact h4 a ha⟩
  exact sI_same_regs s u hr hTIu h

theorem ps_of_same {W : Footprint} {sX : State} {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) :
    Ps W sX m := fun s _ => h s

theorem g_of_ps {W : Footprint} {sX : State} {Iw E : State → Prop} {α : Type} {m : SailM α}
    (h : Ps W sX m) : G (ExecInvW W sX) (ExecInvW W sX) Iw E m := fun s hs => by
  obtain ⟨v, t, hrun, hr, hm, ht⟩ := h s hs
  rw [hrun]
  exact sI_same s t hr hm ht hs

theorem g_pure {Pre Is Iw E : State → Prop} {α : Type} (a : α) (hle : ∀ s, Pre s → Is s) :
    G Pre Is Iw E (pure a : SailM α) := hle

theorem g_bind {Pre Is Is' Iw E : State → Prop} {α β : Type} {a : SailM α} {k : α → SailM β}
    (ha : G Pre Is Iw E a) (hk : ∀ v, G Is Is' Iw E (k v)) :
    G Pre Is' Iw E (a >>= k) := fun s hs => by
  have h0 := ha s hs
  show StepOK Is' Iw E (EStateM.bind a k s)
  simp only [EStateM.bind]
  generalize a s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · exact hk v t h0
  · cases e <;> exact h0

theorem g_ite {Pre Is Iw E : State → Prop} {α : Type} (c : Prop) [Decidable c]
    {p q : SailM α} (hp : G Pre Is Iw E p) (hq : G Pre Is Iw E q) :
    G Pre Is Iw E (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem g_iteH {Pre Is Iw E : State → Prop} {α : Type} {c : Prop} [Decidable c]
    {a b : SailM α} (ha : c → G Pre Is Iw E a) (hb : ¬ c → G Pre Is Iw E b) :
    G Pre Is Iw E (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem g_ite_pos {Pre Is Iw E : State → Prop} {α : Type} {c : Prop} [Decidable c]
    {a b : SailM α} (hc : c) (ha : G Pre Is Iw E a) : G Pre Is Iw E (if c then a else b) := by
  simp only [hc, ↓reduceIte]; exact ha

theorem g_ite_neg {Pre Is Iw E : State → Prop} {α : Type} {c : Prop} [Decidable c]
    {a b : SailM α} (hc : ¬ c) (hb : G Pre Is Iw E b) : G Pre Is Iw E (if c then a else b) := by
  simp only [hc, ↓reduceIte]; exact hb

theorem ge_pure {Pre Is Iw E : State → Prop} {ε α : Type} (a : α) (hle : ∀ s, Pre s → Is s) :
    GE Pre Is Iw E (pure a : SailME ε α) := hle

theorem ge_throwSME {Pre Is Iw E : State → Prop} {ε α : Type} (v : ε)
    (hle : ∀ s, Pre s → Is s) :
    GE Pre Is Iw E (SailME.throw v : SailME ε α) := hle

theorem ge_monadLift {Pre Is Iw E : State → Prop} {ε α : Type} {m : SailM α}
    (hm : G Pre Is Iw E m) : GE Pre Is Iw E (monadLift m : SailME ε α) := fun s hs => by
  have h0 := hm s hs
  show StepOKE Is Iw E (EStateM.map Except.ok m s)
  simp only [EStateM.map]
  generalize m s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · exact h0
  · cases e <;> exact h0

theorem ge_bind {Pre Is Is' Iw E : State → Prop} {ε α β : Type}
    {a : SailME ε α} {k : α → SailME ε β}
    (ha : GE Pre Is Iw E a) (hk : ∀ v, GE Is Is' Iw E (k v)) (hle : ∀ s, Is s → Is' s) :
    GE Pre Is' Iw E (a >>= k) := fun s hs => by
  have h0 := ha s hs
  show StepOKE Is' Iw E (EStateM.bind (ExceptT.run a) (ExceptT.bindCont k) s)
  simp only [EStateM.bind]
  generalize ExceptT.run a s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · cases v with
    | ok x => exact hk x t h0
    | error err =>
      cases err with
      | inl se => cases se <;> exact h0
      | inr ret => exact hle t h0
  · cases e <;> exact h0

theorem ge_ite {Pre Is Iw E : State → Prop} {ε α : Type} (c : Prop) [Decidable c]
    {p q : SailME ε α} (hp : GE Pre Is Iw E p) (hq : GE Pre Is Iw E q) :
    GE Pre Is Iw E (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem g_runSME {Pre Is Iw E : State → Prop} {α : Type} {m : SailME α α}
    (hm : GE Pre Is Iw E m) : G Pre Is Iw E (SailME.run m) := fun s hs => by
  have h0 := hm s hs
  unfold SailME.run
  show StepOK Is Iw E (EStateM.bind (ExceptT.run m) _ s)
  simp only [EStateM.bind]
  generalize ExceptT.run m s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · cases v with
    | ok x => exact h0
    | error err =>
      cases err with
      | inl se => cases se <;> exact h0
      | inr ret => exact h0
  · cases e <;> exact h0

theorem ps_readReg {W : Footprint} {sX : State} {α : Type} (r : RegisterRef Regs α) :
    Ps W sX (readReg r) :=
  ps_of_same fun s => ⟨r.get s.regs, s, rfl, rfl, rfl, rfl⟩

theorem ps_occLabel {W : Footprint} {sX : State} (n : Nat) :
    Ps W sX (occLabel n) :=
  ps_of_same fun s => ⟨nextLabel n s, bumpState n s, occLabel_run n s, rfl, rfl, rfl⟩

theorem ps_isFeatureImplemented {W : Footprint} {sX : State} (f : Feature) :
    Ps W sX (IsFeatureImplemented f) :=
  ps_of_same fun s => ⟨featureAt s.regs f, s, feature_run f s, rfl, rfl, rfl⟩

theorem ps_haveEL {W : Footprint} {sX : State} (el : BitVec 2) :
    Ps W sX (HaveEL el) :=
  ps_of_same fun s => ⟨haveEL s.regs el, s, Regime.haveEL_run el s, rfl, rfl, rfl⟩

private theorem skipState_mte (xs : List Nat) (s : State) :
    (skipState xs s).mem = s.mem ∧ (skipState xs s).tags = s.tags ∧
      (skipState xs s).events = s.events := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih => exact ih (bumpState x s)

theorem ps_el2Enabled {W : Footprint} {sX : State} :
    Ps W sX (EL2Enabled ()) := fun s hs => by
  have hrun := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hmte := skipState_mte (SimdAccess.el2Sites s.regs) s
  exact ⟨SimdAccess.el2At s.regs, skipState (SimdAccess.el2Sites s.regs) s, hrun,
    skipState_regs _ _, hmte.1, hmte.2.1⟩

theorem el2At_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := by
  have hA := hI.1.2
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Exception.Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Exception.Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

theorem g_bind_el2Enabled {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    {k : Bool → SailM β}
    (hk : ∀ v, SimdAccess.el2At sX.regs = v → G (ExecInvW W sX) Is' Iw E (k v)) :
    G (ExecInvW W sX) Is' Iw E (EL2Enabled () >>= k) := fun s hs => by
  have hrun := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hmte := skipState_mte (SimdAccess.el2Sites s.regs) s
  show StepOK Is' Iw E (EStateM.bind (EL2Enabled ()) k s)
  simp only [EStateM.bind, hrun]
  exact hk (SimdAccess.el2At s.regs) (el2At_of_execInvW hs).symm _
    (sI_same s _ (skipState_regs _ _) hmte.1 hmte.2.1 hs)

theorem g_readPSTATE_el0 {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    {k : ProcState → SailM β}
    (h : ∀ v : ProcState, v.EL = EL0 → G (ExecInvW W sX) Is Iw E (k v)) :
    G (ExecInvW W sX) Is Iw E ((readReg Register.PSTATE : SailM ProcState) >>= k) := fun s hs =>
  h _ hs.1.1.1.1.user.el0 s hs

theorem g_xRead64 {Pre Iw E : State → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G Pre Pre Iw E (X_read t 64) := fun s hs => by
  have h1 : ((t ≥b 0) && t ≤b 31) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ht.1, ht.2⟩
  have hok : ∃ v, X_read t 64 s = .ok v s := by
    unfold X_read
    simp only [h1, show (64 == 8 || (64 == 16 || (64 == 32 || 64 == 64))) = true from rfl,
      ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, ite_true]
    split
    · unfold get_R
      have hgp : ∀ n, ∃ v, read_gpr n s = .ok v s := fun n => by
        unfold read_gpr
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | _ + 30 =>
          exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := hgp (Int.toNatChecked t)
      simp only [EStateM.bind, hv]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hok
  rw [hv]; exact hs



theorem g_dcTranslate_bind2 {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hc : DcTrContract W sX Iw E) (cr : CacheRecord) (va : BitVec 64) (size : Int)
    {K : AddressDescriptor → SailM β}
    (hok : ∀ md, IsFault md = false → G (ExecInvW W sX) Is Iw E (K md))
    (hfault : ∀ md, IsFault md = true →
      ∃ (r : BitVec 64) (f : Unit → SailM β), K md = AArch64_Abort r md.fault >>= f) :
    G (ExecInvW W sX) Is Iw E
      (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) := by
  rw [show (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) =
    ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) >>= K)
    from (bind_assoc _ _ _).symm]
  intro u hu
  obtain ⟨hO, hE⟩ := hc.1 cr va size u hu
  show StepOK Is Iw E (EStateM.bind (CreateAccDescDC cr >>= fun acc =>
    AArch64_TranslateAddress va acc true size) K u)
  simp only [EStateM.bind]
  generalize (CreateAccDescDC cr >>= fun acc =>
    AArch64_TranslateAddress va acc true size) u = r at hO hE ⊢
  rcases r with ⟨ad, u'⟩ | ⟨e, u'⟩
  · obtain ⟨hok', hf⟩ := hO ad u' rfl
    show StepOK Is Iw E (K ad u')
    cases hF : IsFault ad
    · exact hok ad hF u' (hok' hF)
    · obtain ⟨shape, data, hregs, htags, hInv⟩ := hf hF
      obtain ⟨r, f, hK⟩ := hfault ad hF
      obtain ⟨final, hab, hdone⟩ := hAbort u r ad.fault u' hu shape data hregs htags hInv
      rw [hK]
      show StepOK Is Iw E (EStateM.bind (AArch64_Abort r ad.fault) f u')
      simp only [EStateM.bind, hab]
      exact ⟨by decide, by simpa [IsExceptionTaken] using hdone⟩
  · have h := hE e u' rfl
    cases e <;> exact h

theorem ge_icTranslate_bind2 {W : Footprint} {sX : State} {Is Iw E : State → Prop} {ε β : Type}
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hc : DcTrContract W sX Iw E) (cr : CacheRecord) (va : BitVec 64) (size : Int)
    {K : AddressDescriptor → SailME ε β}
    (hok : ∀ md, IsFault md = false → GE (ExecInvW W sX) Is Iw E (K md))
    (hfault : ∀ md, IsFault md = true → ∃ (r : BitVec 64) (f : Unit → SailME ε β),
      K md = (monadLift (AArch64_Abort r md.fault) : SailME ε Unit) >>= f) :
    GE (ExecInvW W sX) Is Iw E
      ((monadLift (CreateAccDescIC cr) : SailME ε AccessDescriptor) >>= fun acc =>
        (monadLift (AArch64_TranslateAddress va acc true size) : SailME ε AddressDescriptor) >>=
          K) := by
  intro u hu
  obtain ⟨hO, hE⟩ := hc.2 cr va size u hu
  show StepOKE Is Iw E (EStateM.bind (EStateM.map Except.ok (CreateAccDescIC cr))
    (ExceptT.bindCont fun acc =>
      (monadLift (AArch64_TranslateAddress va acc true size) : SailME ε AddressDescriptor) >>= K)
    u)
  have hbind : (CreateAccDescIC cr >>= fun acc =>
      AArch64_TranslateAddress va acc true size) u =
      EStateM.bind (CreateAccDescIC cr) (fun acc => AArch64_TranslateAddress va acc true size) u :=
    rfl
  rw [hbind] at hO hE
  dsimp only [EStateM.bind] at hO hE
  simp only [EStateM.bind, EStateM.map, ExceptT.bindCont]
  cases h1 : CreateAccDescIC cr u with
  | error e u1 =>
    rw [h1] at hE
    have h := hE e u1 rfl
    cases e <;> exact h
  | ok acc u1 =>
    rw [h1] at hO hE
    dsimp only at hO hE ⊢
    cases h2 : AArch64_TranslateAddress va acc true size u1 with
    | error e u2 =>
      rw [h2] at hE
      have h := hE e u2 rfl
      show StepOKE Is Iw E (EStateM.bind (EStateM.map Except.ok
        (AArch64_TranslateAddress va acc true size)) (ExceptT.bindCont K) u1)
      simp only [EStateM.bind, EStateM.map, h2]
      cases e <;> exact h
    | ok ad u2 =>
      rw [h2] at hO
      show StepOKE Is Iw E (EStateM.bind (EStateM.map Except.ok
        (AArch64_TranslateAddress va acc true size)) (ExceptT.bindCont K) u1)
      simp only [EStateM.bind, EStateM.map, ExceptT.bindCont, h2]
      obtain ⟨hok', hf⟩ := hO ad u2 rfl
      cases hF : IsFault ad
      · exact hok ad hF u2 (hok' hF)
      · obtain ⟨shape, data, hregs, htags, hInv⟩ := hf hF
        obtain ⟨r, f, hK⟩ := hfault ad hF
        obtain ⟨final, hab, hdone⟩ := hAbort u r ad.fault u2 hu shape data hregs htags hInv
        rw [hK]
        show StepOKE Is Iw E (EStateM.bind (EStateM.map Except.ok (AArch64_Abort r ad.fault))
          (ExceptT.bindCont f) u2)
        simp only [EStateM.bind, EStateM.map, hab]
        exact ⟨by decide, by simpa [IsExceptionTaken] using hdone⟩

end IsaWitness.ModelIface.Step.S3DcVa
