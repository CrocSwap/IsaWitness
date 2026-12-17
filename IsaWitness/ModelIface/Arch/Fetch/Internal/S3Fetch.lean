/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Exc
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Fetch
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3FetchKeep
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3FetchScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptEdscr
import IsaWitness.ModelIface.Arch.Exception.Internal.Entry
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk

@[expose] public noncomputable section

/-!
# S3 Part (b): Pure-Arch Fetch + Post-Entry Epilogue Facts (`S3Fetch`)

Provides `fetchFault_entry_post`, `fetchAlign_entry_post`, `fetchScopeNS_of_same`,
`s4_fetchInstr_mapped`, `fetchWord_readWordLE`, `singleAlt`, `faultNoUpdate`, and
`ifetchAcc_run` for `Cycle.Proof.S3V2.PartFetch`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Arch.Fetch.Internal
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.ModelIface.Arch.S3FetchKeep IsaWitness.ModelIface.Arch.S3FetchScope
open IsaWitness.ModelIface.Arch.S3Interrupt

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Arch.S3Fetch

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]

/-! ## `FetchScopeNS` across `Drive.Same` -/

private theorem drawAccess (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

private theorem ifetchAcc_scoped {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (nonsecure : security0 s.regs = .SS_NonSecure) :
    ∃ a, ifetchAcc s = some a ∧
      a.el = EL0 ∧ a.ss = .SS_NonSecure ∧ a.acctype = .AccessType_IFETCH ∧
      (a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
        a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false) ∧
      accessOf a true = fetchAccess := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok .SS_NonSecure u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht, nonsecure]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _; rw [hu]
    simp only [bind, EStateM.bind, read, hel,
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts.genMpamIFetch_run
        _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _; rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem fetchScopeNS_of_same {s t : State} (same : Drive.Same s t) (sc : FetchScopeNS s) :
    FetchScopeNS t := by
  obtain ⟨acc, c, ha, hs⟩ := sc.scope
  have hs' := IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
    hs same.1 same.2.1
  obtain ⟨valid, nonsecure⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.scope_security hs
  obtain ⟨a, ha', hel0, hss, hkind, hplain, hacc⟩ := ifetchAcc_scoped hs'.execEL0 hs'.noA32
    hs'.aa64el0 hs'.aarch64 (same.1.symm ▸ valid) (same.1.symm ▸ nonsecure)
  obtain ⟨_, _, _, rfl, _, hfa, _, _⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts.ifetchAcc_run ha
  refine ⟨same.1 ▸ sc.el0, same.1 ▸ sc.aarch64, same.1 ▸ sc.legal,
    by rw [same.1]; exact sc.aligned, same.1 ▸ sc.softwareStepOff,
    ⟨a, c, ha',
     { cfg := by rw [same.1]; exact hs'.cfg
       el0 := hel0
       nonsecure := hss
       kind := Or.inr (Or.inl hkind)
       plain := hplain
       s1on := by
         have h1 := hs'.s1on
         rcases hs'.kind with hk | hk | hk
         · simp [accessOf, fetchAccess, hk] at hfa; exact absurd hfa.1 (by decide)
         · rwa [hk, ← hkind] at h1
         · simp [accessOf, fetchAccess, hk] at hfa; exact absurd hfa.1 (by decide)
       execEL0 := hs'.execEL0
       aarch64 := hs'.aarch64
       aa64el0 := hs'.aa64el0
       noA32 := hs'.noA32
       curSS := by rw [hss, ← hs'.nonsecure]; exact hs'.curSS
       noSPE := hs'.noSPE
       debugQuiet := hs'.debugQuiet
       descMem := by
         rw [same.1, hacc, ← hfa]
         exact hs'.descMem }⟩⟩

/-! ## Post-entry `__BranchTaken`, `_EDSCR`, and epilogue controls -/

private def EndsTaken {α : Type} (x : SailM α) : Prop :=
  ∀ s v t, x s = .ok v t → Register.__BranchTaken.get t.regs = true

private theorem endsTaken_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (h : ∀ v, EndsTaken (k v)) : EndsTaken (m >>= k) := by
  intro s v t hrun
  simp only [bind, EStateM.bind] at hrun
  split at hrun
  · exact h _ _ _ _ hrun
  · cases hrun

private theorem endsTaken_write : EndsTaken (writeReg Register.__BranchTaken true) := by
  intro s v t h; cases h; rfl

private theorem branchTo_taken {n : Nat} (target : BitVec n) (bt : BranchType) (c : Bool) :
    EndsTaken (BranchTo target bt c) := by
  unfold BranchTo
  refine endsTaken_bind fun _ => ?_
  dsimp only
  split <;> exact endsTaken_bind fun _ => endsTaken_write

private theorem vecTail_taken (vo : Int) : EndsTaken (Exception.vecTail vo) := by
  unfold Exception.vecTail
  exact endsTaken_bind fun _ => branchTo_taken _ _ _

private theorem post5_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (vo : Int) (spsr : BitVec 64) :
    EndsTaken (Exception.post5 el rec ret off false false vo spsr) := by
  rw [Exception.post5_split, Exception.p5R_split]
  repeat' (first | exact vecTail_taken _ | apply endsTaken_bind; intro _)

private theorem entry_cut_facts (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (e tE : State) (ctx : Iesb.EntryCtx el e)
    (quiet : CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE) :
    Register.__BranchTaken.get tE.regs = true ∧
      Register._EDSCR.get tE.regs = Register._EDSCR.get e.regs := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Iesb.takeException_segment el rec ret off e tE ctx quiet _ hrun
  have path : EntrySeg2 el rec ret off e _ w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, -, -, -, -, -, -, -, h6, hw6, -, -⟩ :=
    takeException_cuts_of_segment el rec ret off e ctx quiet _ w path
  have hregs : tE.regs = w.regs := congrArg Prod.fst same
  refine ⟨?_, ?_⟩
  · rw [hregs, hw6]
    exact post5_taken el rec' ret off vo spsr u5 () u6 h6
  · exact takeException_preserves_edscr el hel rec ret off e tE ctx quiet hrun

private def keptControls (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, Register.MDSCR_EL1.get r,
   Register.SPESampleInFlight.get r, Register.ShouldAdvanceIT.get r)

private def changesKept (loc : Loc) : Bool :=
  decide (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨
    loc = .bBitVec_64 .MDSCR_EL1 ∨ loc = .bBool .SPESampleInFlight ∨
    loc = .field .ShouldAdvanceIT)

private theorem copy_kept (loc : Loc) (s t : Regs) (kept : changesKept loc = false) :
    keptControls (loc.copy s t) = keptControls t := by
  cases loc with
  | field name => cases name <;> first | rfl | exact absurd kept (by decide)
  | bBitVec_64 k =>
    have scr : k ≠ .SCR_EL3 := fun eq => by subst eq; exact absurd kept (by decide)
    have md : k ≠ .MDSCR_EL1 := fun eq => by subst eq; exact absurd kept (by decide)
    simp [keptControls, Loc.copy, Register.SCR_EL3, Register.MDSCR_EL1, Regs.ref_BitVec_64,
      RegMap.set, scr, md, Ne.symm scr, Ne.symm md]
  | bBool k =>
    have idle : k ≠ .SPESampleInFlight := fun eq => by subst eq; exact absurd kept (by decide)
    simp [keptControls, Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool,
      RegMap.set, idle, Ne.symm idle]
  | _ => rfl

private theorem restore_kept (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesKept loc = false) :
    keptControls (fp.restore s t) = keptControls t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [restore_cons, ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_kept _ _ _ (disjoint _ List.mem_cons_self)]

private theorem entry_keptControls {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) (s t : Regs) :
    keptControls ((entryFootprint el
      (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore s t) = keptControls t := by
  apply restore_kept
  have all : ((entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).all
      fun l => !changesKept l) = true := by
    rcases hel with rfl | rfl <;> decide
  intro loc member
  have valid := List.all_eq_true.mp all loc member
  cases h : changesKept loc <;> simp_all

private def keptS (r : Regs) := (keptControls r, Register._EDSCR.get r)

private def changesKeptS (loc : Loc) : Bool :=
  changesKept loc || decide (loc = .bBitVec_32 ._EDSCR)

private theorem copy_keptS (loc : Loc) (s t : Regs) (kept : changesKeptS loc = false) :
    keptS (loc.copy s t) = keptS t := by
  have h1 : changesKept loc = false := by
    unfold changesKeptS at kept; cases h : changesKept loc <;> simp_all
  have h2 : loc ≠ .bBitVec_32 ._EDSCR := fun eq => by
    subst eq; simp [changesKeptS] at kept
  refine Prod.ext (copy_kept loc s t h1) ?_
  cases loc with
  | bBitVec_32 k =>
    have hk : k ≠ ._EDSCR := fun eq => h2 (congrArg Loc.bBitVec_32 eq)
    simp [keptS, Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, hk, Ne.symm hk]
  | field f => cases f <;> rfl
  | _ => rfl

private theorem restore_keptS (fp : Footprint) (s t : Regs)
    (disjoint : ∀ loc ∈ fp, changesKeptS loc = false) :
    keptS (fp.restore s t) = keptS t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [restore_cons, ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_keptS _ _ _ (disjoint _ List.mem_cons_self)]

/-- Epilogue-readiness postcondition matching `Step.S3SyncEnd.Facts.syncEnd_of_epilogueReady`. -/
def FetchEntryPost (s tE : State) : Prop :=
  Register.SPESampleInFlight.get tE.regs = false ∧
  (Register.ShouldAdvanceSS.get tE.regs = true →
    featureAt tE.regs .FEAT_RME = false ∧
    haveEL tE.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
    noAArch32Above tE.regs ∧
    featureAt tE.regs .FEAT_AA64EL0 = true ∧
    (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) ∧
  Register.ShouldAdvanceIT.get tE.regs = false ∧
  Register.__BranchTaken.get tE.regs = true ∧
  Register._EDSCR.get tE.regs = Register._EDSCR.get s.regs

private theorem entry_post_from (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e tE : State)
    (ctx : Iesb.EntryCtx el e) (quiet : CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE)
    (hregs : Cycle.fetchEntryFp.restore s.regs e.regs = s.regs)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (sec : NonSecureCycle s.regs)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (el2 : el = 2#2 → (Regime.el2Enabled e).1 = true)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false) :
    FetchEntryPost s tE := by
  have hk : keptS e.regs = keptS s.regs := by
    have all : (Cycle.fetchEntryFp.all fun l => !changesKeptS l) = true := by decide
    have h := restore_keptS Cycle.fetchEntryFp s.regs e.regs (fun loc member => by
      have valid := List.all_eq_true.mp all loc member
      cases h : changesKeptS loc <;> simp_all)
    rw [hregs] at h; exact h.symm
  simp only [keptS, keptControls, Prod.mk.injEq] at hk
  obtain ⟨⟨hFIe, hSCRe, hMDe, hSPEe, hITe⟩, hEDe⟩ := hk
  have featE (f : Feature) : featureAt e.regs f = featureAt s.regs f := by
    unfold featureAt; rw [hFIe]
  have h32e : noAArch32Above e.regs :=
    ⟨(featE _).trans h32.1, (featE _).trans h32.2.1, (featE _).trans h32.2.2⟩
  have h64e : featureAt e.regs .FEAT_AA64EL0 = true := (featE _).trans h64
  have hel2At : el = 2#2 → el2At e.regs = true := by
    intro at2
    have query := IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run e
    rw [el2 at2] at query
    have canonical := IsaWitness.Std.Mem.el2_run e.regs h32e h64e e rfl
    exact (EStateM.Result.ok.inj (canonical.symm.trans query)).1
  have hR := ((EntryIesbObserved.Facts.takeException_observed el rec ret off e ctx quiet).2
    _ tE hrun).2
  obtain ⟨q, d, _, _, _, hps, _, _, hfp, _, _⟩ := hR
  have saved := entry_keptControls hel e.regs tE.regs
  rw [hfp] at saved
  simp only [keptControls, Prod.mk.injEq] at saved
  obtain ⟨hFI, hSCR, hMD, hSPE, hIT⟩ := saved
  have feat (f : Feature) : featureAt tE.regs f = featureAt e.regs f := by
    unfold featureAt; rw [hFI]
  have hEL : tE.regs.PSTATE.EL = el := by
    rw [hps]; simp only [entryPState, apply_ite ProcState.EL, ite_self]
  have at2 : el2At tE.regs = el2At e.regs := by
    simp only [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, feat, hSCR]
  have helNe : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  obtain ⟨hBT, hED⟩ := entry_cut_facts el helNe rec ret off e tE ctx quiet hrun
  refine ⟨hSPE.symm.trans (hSPEe.trans idle), fun _ => ?_,
    hIT.symm.trans (hITe.trans hnoIT), hBT, hED.trans hEDe⟩
  exact ⟨(feat _).trans ((featE _).trans sec.1),
    by simpa only [haveEL, feat, featE] using sec.2.1,
    by rw [← hSCR, hSCRe]; exact sec.2.2,
    ⟨(feat _).trans h32e.1, (feat _).trans h32e.2.1, (feat _).trans h32e.2.2⟩,
    (feat _).trans h64e,
    fun h2 => by rw [at2]; exact hel2At (hEL.symm.trans h2),
    by rw [← hMD, hMDe]; exact noStep⟩

private theorem same_refl' (s : State) : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩

private theorem userCtx_congr' {s t : State} (u : Debug.UserCtx s) (h : t.regs = s.regs) :
    Debug.UserCtx t :=
  ⟨h ▸ u.el0, h ▸ u.aarch64, h ▸ u.noAArch32Above, h ▸ u.securityEncoding,
   h ▸ u.aa64el0, h ▸ u.pmuCounters⟩

/-- `fetchFault_entry_cut` with the routed level: the stage-1 instruction abort from EL0 is
taken to `abortTarget (EL2Enabled) HCR_EL2.TGE false`, EL1 or EL2, never EL3 (D2376 V2f-2b-2). -/
theorem fetchFault_entry_cut_lvl (s : State) (user : Debug.UserCtx s)
    (hHalted : haltedAt s.regs = false)
    (hMdscrSS : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hSpeIdle : Register.SPESampleInFlight.get s.regs = false)
    (hQuiet : CatchQuiet s) (scope : FetchScopeNS s) (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs) (hsec : NonSecureCycle s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ tE : State,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .instrAbort s tE ∧
      FetchEntryPost s tE ∧
      ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        Cycle.fetchEntryFp.restore s.regs entry.regs = s.regs ∧
        Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) tE ∧
        (el = 1#2 ∨ el = 2#2) ∧
        el = abortTarget (Regime.el2Enabled entry).1
          ((Register.HCR_EL2.get entry.regs).getLsbD 27) false := by
  obtain ⟨ad, beforeAbort, tail, shape, access, ctxAbort, hAbortMem, hAbortTags, gp, hAbortRegs,
      hFetchEq⟩ :=
    fetchAbortCutM s scope c hcfg allFaults user hsync.2.2 noUpd
  have hAbortPC : beforeAbort.regs._PC = s.regs._PC := by rw [hAbortRegs]; cases gp <;> rfl
  have hHaltedAbort : haltedAt beforeAbort.regs = false := by
    rw [hAbortRegs]; cases gp <;> exact hHalted
  have hQuietAbort : CatchQuiet beforeAbort := by
    unfold CatchQuiet; rw [hAbortRegs]; cases gp <;> exact hQuiet
  have hLivenessAbort : EntryLivenessConfig beforeAbort.regs := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hAbortRegs]; cases gp <;> rfl
    have hint : beforeAbort.regs.bank_Int = s.regs.bank_Int := by
      rw [hAbortRegs]; cases gp <;> rfl
    have hfeat : ∀ f, featureAt beforeAbort.regs f = featureAt s.regs f := fun f => by
      simp [featureAt, hfi]
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1,
       by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : beforeAbort.regs.bank_Int .__max_implemented_sveveclen =
            s.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : beforeAbort.regs.bank_Int .__max_implemented_smeveclen =
            s.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hNoRmeAbort : featureAt beforeAbort.regs .FEAT_RME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.1
  have hNoTmeAbort : featureAt beforeAbort.regs .FEAT_TME = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.2.1
  have hNoPfarAbort : featureAt beforeAbort.regs .FEAT_PFAR = false := by
    have hfi : beforeAbort.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hAbortRegs]; cases gp <;> rfl
    simp [featureAt, hfi]; exact hsync.1.2.2.2.2.2.1
  obtain ⟨u, hDebug, uRegs, uMem, uTags, _⟩ :=
    AbortHandoff.Facts.Part0.rq_isDebugException beforeAbort ad.fault shape beforeAbort
      (same_refl' beforeAbort)
  have hKind : (ad.fault.access.acctype == .AccessType_IFETCH) = true := by rw [access]; rfl
  have hGpc : (ad.fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have hRoute : AArch64_Abort s.regs._PC ad.fault beforeAbort =
      instructionAbortRoute AArch64_TakeException s.regs._PC ad.fault u := by
    rw [← S4Frames.Facts.fetchAbortRoute_agrees]
    simp only [fetchAbortRoute, bind, EStateM.bind, hDebug, Bool.false_eq_true, ite_false, ite_true,
      hGpc, Pure.pure, EStateM.pure, hKind]
  have userU := userCtx_congr' ctxAbort uRegs
  have noAsync : ad.fault.statuscode ≠ .Fault_AsyncExternal := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> intro he <;> cases he
  obtain ⟨Y, tPre, ⟨rec, b, bs, kept, rfl⟩, ts, ht⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts.instructionAbortRoute_lead
      AArch64_TakeException s.regs._PC ad.fault u _ false _ _ shape.noGpc
      (Or.inl userU.el0) noAsync
      (AbortHandoff.Facts.Part0.rq_isExternalAbort u ad.fault shape)
      (AbortHandoff.Facts.Part0.rq_dfault u)
      (AbortHandoff.Facts.Part0.rq_rme u)
      (AbortHandoff.Facts.Part0.rq_el2Enabled u userU.noAArch32Above.2.2)
      (AbortHandoff.Facts.Part0.rq_isSecondStage u ad.fault shape)
      (fun t same => AbortHandoff.Facts.Part0.keeps_absyn _ _ _ _ t
        (userCtx_congr' userU same.1) shape)
  obtain ⟨s', hSyn, _, _, _, _⟩ := kept
  have bRegs : b.regs = beforeAbort.regs := bs.1.trans uRegs
  have bPfar : featureAt b.regs .FEAT_PFAR = false := by rwa [bRegs]
  obtain ⟨rKind, rPa⟩ :=
    ArchFacts.Exception.EntryAbortRoute.Facts.instructionAbortSyndrome_fields
      _ _ _ b s' rec shape bPfar hSyn
  obtain ⟨entry, hLog, logRegs, logMem, logTags⟩ :
      ∃ out, take_exception (some ad.fault) tPre = .ok () out ∧
        out.regs = tPre.regs ∧ out.mem = tPre.mem ∧ out.tags = tPre.tags :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled u).1
    ((Register.HCR_EL2.get u.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget; split; exact Or.inr rfl; exact Or.inl rfl
  have targetEnabled (atEl2 : target = EL2) : (Regime.el2Enabled u).1 = true :=
    AbortTarget.Facts.abortTarget_el2 _ _ _ atEl2
  have entryRegs := logRegs.trans ts.1
  have entryFrame : entry.regs = beforeAbort.regs := entryRegs.trans uRegs
  have entryEl2 (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (AbortHandoff.Facts.Part1.el2Enabled_congr u entry entryRegs
      userU.noAArch32Above.2.2).trans (targetEnabled is2)
  have ctx := S4Frames.Facts.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr' userU entryRegs) (by rwa [entryFrame])
    (by rwa [entryFrame]) (by rwa [entryFrame]) target targetLevels entryEl2
  have entryQuiet : CatchQuiet entry := by unfold CatchQuiet at *; rwa [entryFrame]
  have configuration : EntryLivenessConfig entry.regs := by rwa [entryFrame]
  have kind : EntryLivenessKind rec.exceptype := by
    rw [rKind]; exact (EntryLiveness.Facts.entryLivenessKind_iff _).2 (by simp)
  have length : EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [rKind, EntryReportRuns.Facts.entryReportReadsLength_iff]; simp
  have hUPC : u.regs._PC = s.regs._PC := (congrArg Regs._PC uRegs).trans hAbortPC
  obtain ⟨final, finished⟩ := EntryLiveness.Facts.takeException_el0_taken target rec u.regs._PC 0
    entry ctx entryQuiet (by rw [entryRegs]; exact userU.el0) configuration
    (EntryLiveness.Facts.EntryLivenessRecord_intro kind length rPa)
  have hObs := (EntryIesbObserved.Facts.takeException_observed target rec u.regs._PC 0 entry ctx
    entryQuiet).2 (.Error_ExceptionTaken ()) final finished
  have hReceipt : Iesb.Receipt Iesb.entrySub target rec s.regs._PC 0 entry final := by
    have hR := hObs.2; rwa [hUPC] at hR
  have hCls : Cycle.ExceptionClass.ofException rec.exceptype = .instrAbort := by rw [rKind]; rfl
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hFetchEq]
    simp only [bind, EStateM.bind, hRoute, ht, hLog]
    dsimp only [target] at finished
    rw [finished]
  have hEntryMem : entry.mem = s.mem := logMem.trans (ts.2.1.trans (uMem.trans hAbortMem))
  have hEntryTags : entry.tags = s.tags := logTags.trans (ts.2.2.1.trans (uTags.trans hAbortTags))
  have hEntryRegs : Cycle.fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryFrame, hAbortRegs]
    cases gp
    · exact S4ExcFrames.Facts.fetchEntryFp_restore_cut s.regs
    · exact S4ExcFrames.Facts.fetchEntryFp_restore_igp _ s.regs
  have hrunF : AArch64_TakeException target rec s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [← hUPC]; exact finished
  exact ⟨final, hFetchFinal,
    Cycle.Proof.excFrom_of_entry .instrAbort target targetLevels rec s.regs._PC 0 s entry final
      ctx entryQuiet hrunF hReceipt hCls.symm (by rw [reports, rKind]; rfl) (by rw [rKind]; rfl)
      user.aarch64 hEntryRegs hEntryMem hEntryTags,
    entry_post_from target targetLevels rec s.regs._PC 0 s entry final ctx entryQuiet hrunF
      hEntryRegs hSpeIdle hMdscrSS hsec user.noAArch32Above user.aa64el0 entryEl2 hIT,
    ⟨entry, target, rec, hEntryRegs, ctx, entryQuiet, hrunF, targetLevels, by
      show abortTarget _ _ _ = _
      rw [AbortHandoff.Facts.Part1.el2Enabled_congr u entry entryRegs userU.noAArch32Above.2.2,
        entryRegs]⟩⟩

/-- Faulting fetch at `s` with both `ExceptionOutcomeFrom` and `FetchEntryPost`. -/
theorem fetchFault_entry_cut (s : State) (user : Debug.UserCtx s)
    (hHalted : haltedAt s.regs = false)
    (hMdscrSS : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hSpeIdle : Register.SPESampleInFlight.get s.regs = false)
    (hQuiet : CatchQuiet s) (scope : FetchScopeNS s) (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs) (hsec : NonSecureCycle s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ tE : State,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .instrAbort s tE ∧
      FetchEntryPost s tE ∧
      ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        Cycle.fetchEntryFp.restore s.regs entry.regs = s.regs ∧
        Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) tE := by
  obtain ⟨tE, run, outcome, post, entry, el, rec, hregs, ctx, quiet, hrun, -⟩ :=
    fetchFault_entry_cut_lvl s user hHalted hMdscrSS hSpeIdle hQuiet scope c hcfg allFaults noUpd
      hsync hsec hIT
  exact ⟨tE, run, outcome, post, entry, el, rec, hregs, ctx, quiet, hrun⟩

theorem fetchFault_entry_post (s : State) (user : Debug.UserCtx s)
    (hHalted : haltedAt s.regs = false)
    (hMdscrSS : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hSpeIdle : Register.SPESampleInFlight.get s.regs = false)
    (hQuiet : CatchQuiet s) (scope : FetchScopeNS s) (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs) (hsec : NonSecureCycle s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ tE : State,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .instrAbort s tE ∧
      FetchEntryPost s tE := by
  obtain ⟨t, run, outcome, post, _⟩ :=
    fetchFault_entry_cut s user hHalted hMdscrSS hSpeIdle hQuiet
      scope c hcfg allFaults noUpd hsync hsec hIT
  exact ⟨t, run, outcome, post⟩

private theorem syndrome_mt (u : State) :
    ((SimdAccess.syndrome u).2.mem, (SimdAccess.syndrome u).2.tags) = (u.mem, u.tags) := by
  unfold SimdAccess.syndrome; dsimp only; split <;> rfl

private theorem el2En_mt (s : State) :
    ((Regime.el2Enabled s).2.mem, (Regime.el2Enabled s).2.tags) = (s.mem, s.tags) := by
  have h := Cycle.Proof.el2en_mt () s
  rw [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run] at h
  exact h

private theorem pcAlignmentFault_routeM' (u : State) (el0 : u.regs.PSTATE.EL = 0#2)
    (h3 : featureAt u.regs .FEAT_AA32EL3 = false) :
    ∃ (target : BitVec 2) (entry : State),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = u.regs ∧ entry.mem = u.mem ∧ entry.tags = u.tags ∧
      AArch64_PCAlignmentFault () u =
        AArch64_TakeException target
          { (SimdAccess.syndrome u).1 with
            exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC }
          u.regs._PC ((BitVec.toNat 0x0#4 : Nat) : Int) entry := by
  let s1 := (SimdAccess.syndrome u).2
  have r1 : s1.regs = u.regs :=
    IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.syndrome_regs u
  let s2 := (Regime.el2Enabled s1).2
  have r2 : s2.regs = u.regs :=
    (IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_regs s1).trans r1
  have mt2 : (s2.mem, s2.tags) = (u.mem, u.tags) := (el2En_mt s1).trans (syndrome_mt u)
  have m2 : s2.mem = u.mem := congrArg Prod.fst mt2
  have t2 : s2.tags = u.tags := congrArg Prod.snd mt2
  have e2 : (Regime.el2Enabled s2).1 = (Regime.el2Enabled s1).1 :=
    AbortHandoff.Facts.Part1.el2Enabled_congr s1 s2
      (IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_regs s1)
      (by rw [r1]; exact h3)
  have pcS1 : s1.regs._PC = u.regs._PC := by rw [r1]
  have elS1 : s1.regs.PSTATE.EL = 0#2 := by rw [r1]; exact el0
  unfold AArch64_PCAlignmentFault
  simp only [bind, EStateM.bind, thisInstrAddr_run,
    IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.exceptionSyndrome_run]
  rw [show (readReg Register.PSTATE : SailM ProcState) s1 = .ok s1.regs.PSTATE s1 from rfl]
  have cond : ((0#2 : BitVec 2).toNat >b EL1.toNat) = false := by decide
  have pcEq : (SimdAccess.syndrome u).snd.regs._PC = u.regs._PC := pcS1
  simp only [elS1, cond, Bool.false_eq_true, ite_false, pcEq]
  simp only [EStateM.bind, IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run]
  cases hb : (Regime.el2Enabled (SimdAccess.syndrome u).2).1
  · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, m2,
      (by first | exact t2 | trivial), ?_⟩
    simp [pure, EStateM.pure]; rfl
  · simp only [ite_true]
    have rd : (readReg Register.HCR_EL2 : SailM (BitVec 64)) (Regime.el2Enabled s1).snd =
        .ok (Register.HCR_EL2.get s2.regs) s2 := rfl
    simp only [EStateM.bind, rd, pure, EStateM.pure]
    by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s2.regs) = 1#1
    · refine ⟨EL2, s2, Or.inr rfl, (fun _ => e2.trans hb), r2, m2,
        (by first | exact t2 | trivial), ?_⟩
      have tge' : _get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 := tge
      simp [tge']
    · refine ⟨EL1, s2, Or.inl rfl, (fun h => absurd h (by decide)), r2, m2,
      (by first | exact t2 | trivial), ?_⟩
      have tge' : ¬_get_HCR_EL2_Type_TGE (s2.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1 :=
        tge
      simp [tge']

/-- Misaligned-PC fetch at `s` with both `ExceptionOutcomeFrom` and `FetchEntryPost`. -/
theorem fetchAlign_entry_cut (s : State) (user : Debug.UserCtx s)
    (hHalted : haltedAt s.regs = false)
    (hMdscrSS : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hSpeIdle : Register.SPESampleInFlight.get s.regs = false)
    (hQuiet : CatchQuiet s) (hUnaligned : s.regs._PC.toNat % 4 ≠ 0)
    (hsync : CycleSynchronousEntryConfig s.regs) (hsec : NonSecureCycle s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ tE : State,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .alignment s tE ∧
      FetchEntryPost s tE ∧
      ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
        Cycle.fetchEntryFp.restore s.regs entry.regs = s.regs ∧
        Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) tE := by
  obtain ⟨u, k, frame, hEq⟩ := S4Frames.Facts.fetchInstr_pcAlignment_cut s user.el0
    user.noAArch32Above user.aa64el0 user.aarch64 user.securityEncoding hMdscrSS hUnaligned
  have uRegs : u.regs = cutRegs s := frame.1
  have userU : Debug.UserCtx u := S4Frames.Facts.userCtx_cutRegs user uRegs
  obtain ⟨target, entry, levels, enabled, entryRegs, entryMem, entryTags, route⟩ :=
    pcAlignmentFault_routeM' u userU.el0 userU.noAArch32Above.2.2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome u).1 with
      exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC }
  have entryCut : entry.regs = cutRegs s := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := userCtx_congr' userU entryRegs
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryCut]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryCut]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by
    simp [featureAt, hfi]
  have ctx := S4Frames.Facts.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) userE
    (by rw [entryCut]; exact hHalted) (by rw [hfeat]; exact hsync.1.2.2.2.2.1)
    (by rw [hfeat]; exact hsync.2.1) target levels enabled
  have quiet : CatchQuiet entry := by unfold CatchQuiet; rw [entryCut]; exact hQuiet
  have configuration : EntryLivenessConfig entry.regs := by
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1,
       by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : entry.regs.bank_Int .__max_implemented_sveveclen =
            s.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : entry.regs.bank_Int .__max_implemented_smeveclen =
            s.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  have hOff : ((BitVec.toNat 0x0#4 : Nat) : Int) = 0 := rfl
  rw [hOff] at route
  obtain ⟨final, finished⟩ := S4Frames.Facts.takeException_el0_taken_fetchKind target exc
    u.regs._PC 0 entry ctx quiet userE.el0 configuration (Or.inl rfl)
    (Cycle.Proof.syndrome_pavalid u)
  have hObs := (EntryIesbObserved.Facts.takeException_observed target exc u.regs._PC 0 entry ctx
    quiet).2 (.Error_ExceptionTaken ()) final finished
  have hFetchFinal : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    rw [hEq]; simp only [bind, EStateM.bind, route]; rw [finished]
  have hEntryMem : entry.mem = s.mem := entryMem.trans frame.2.1
  have hEntryTags : entry.tags = s.tags := entryTags.trans frame.2.2.2.2.2.2
  have hEntryRegs : Cycle.fetchEntryFp.restore s.regs entry.regs = s.regs := by
    rw [entryCut]; exact S4ExcFrames.Facts.fetchEntryFp_restore_cut s.regs
  exact ⟨final, hFetchFinal,
    Cycle.Proof.excFrom_of_entry .alignment target levels exc u.regs._PC 0 s entry final
      ctx quiet finished hObs.2 rfl rfl rfl user.aarch64 hEntryRegs hEntryMem hEntryTags,
    entry_post_from target levels exc u.regs._PC 0 s entry final ctx quiet finished
      hEntryRegs hSpeIdle hMdscrSS hsec user.noAArch32Above user.aa64el0 enabled hIT,
    ⟨entry, target, exc, hEntryRegs, ctx, quiet, by
        have pc : u.regs._PC = s.regs._PC := by rw [uRegs]; rfl
        rwa [pc] at finished⟩⟩

theorem fetchAlign_entry_post (s : State) (user : Debug.UserCtx s)
    (hHalted : haltedAt s.regs = false)
    (hMdscrSS : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hSpeIdle : Register.SPESampleInFlight.get s.regs = false)
    (hQuiet : CatchQuiet s) (hUnaligned : s.regs._PC.toNat % 4 ≠ 0)
    (hsync : CycleSynchronousEntryConfig s.regs) (hsec : NonSecureCycle s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ tE : State,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .alignment s tE ∧
      FetchEntryPost s tE := by
  obtain ⟨t, run, outcome, post, _⟩ :=
    fetchAlign_entry_cut s user hHalted hMdscrSS hSpeIdle hQuiet
      hUnaligned hsync hsec hIT
  exact ⟨t, run, outcome, post⟩

theorem singleAlt_arch : SingleAlt := IsaWitness.Std.Translate.singleAlt

theorem faultNoUpdate_arch : FaultNoUpdate := IsaWitness.Std.Translate.faultNoUpdate

theorem haltedAt_of_off_arch {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
  obtain ⟨w, hw, -, -, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  injection hrun with hw' _
  subst hw'
  have e1 : Register._EDSCR.get s.regs = s.regs.bank_BitVec_32 Bank_BitVec_32._EDSCR := rfl
  have e2 : Register.MDCCSR_EL0.get s.regs = s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0 := rfl
  rw [e1, e2] at hst
  unfold haltedAt
  rw [e1, e2]
  rcases hst with hst | hst <;> simp [hst]

end IsaWitness.ModelIface.Arch.S3Fetch
