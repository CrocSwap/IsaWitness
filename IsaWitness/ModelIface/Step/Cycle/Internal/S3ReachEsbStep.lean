/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsb
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2aClosure
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Cycle.Internal.S3MemHelpers

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.ModelIface.Step.S3ReachEsb
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

private def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

source_projection_frame br_keep : fun (el : BitVec 2) => BranchRecordAllowed el using rmte
source_projection_frame sp_keep : fun (u : Unit) => StatisticalProfilingEnabled u using rmte

private def notS4Write : Loc → Bool
  | .bBitVec_32 ._EDSCR => false
  | .field .ShouldAdvanceIT => false
  | .field .ShouldAdvanceSS => false
  | _ => true

private theorem agreeAt_s4Regs (r : Regs) (l : Loc) (hl : notS4Write l = true) :
    UserView.LocAlg.AgreeAt l r (IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs r) := by
  unfold IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs
  cases l with
  | pstate pf =>
    cases pf <;> rfl
  | field fld =>
    cases fld <;> first | rfl | (simp [notS4Write] at hl)
  | gpr i =>
    change Loc.copy (.gpr i) r _ = _
    simp only [Loc.copy]; congr 1; simp [Vector.set_getElem_self]
  | z i =>
    change Loc.copy (.z i) r _ = _
    simp only [Loc.copy]; congr 1; simp [Vector.set_getElem_self]
  | nzcv => rfl
  | vlow i =>
    change Loc.copy (.vlow i) r _ = _
    simp only [Loc.copy]
    congr 1
    exact congrArg Regs._Z (UserView.LocAlg.copy_self (.vlow i) r)
  | p i =>
    change Loc.copy (.p i) r _ = _
    simp only [Loc.copy]; congr 1; simp [Vector.set_getElem_self]
  | bBitVec_32 k =>
    have hne : k ≠ ._EDSCR := by
      intro h; subst h; simp [notS4Write] at hl
    simp only [UserView.LocAlg.AgreeAt, Loc.copy]
    congr 1; funext x; simp [RegMap.set]
    rintro rfl; simp [hne]
  | _ =>
    simp only [UserView.LocAlg.AgreeAt, Loc.copy]
    congr 1; funext x; simp [RegMap.set]; rintro rfl; rfl

private theorem agree_s4Regs (ls : List Loc) (hall : ls.all notS4Write = true) (r : Regs) :
    Agree ls r (IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs r) :=
  fun l hl => agreeAt_s4Regs r l (List.all_eq_true.1 hall l hl)

private theorem answers_of_branchReads {α : Type} {p : SailM α} {s t : State} {v : α}
    (hq : ActionRequires Cycle.Proof.S3Narrow.branchReads p)
    (hf : Preserves rmte p)
    (hagree : Agree Cycle.Proof.S3Narrow.branchReads s.regs t.regs)
    (hmem : t.mem = s.mem) (htags : t.tags = s.tags) (hev : t.events = s.events)
    (hans : Debug.Answers p s v) :
    Debug.Answers p t v := by
  intro u hsame
  let u0 : State := { u with regs := s.regs }
  have hsame0 : Exception.Drive.Same s u0 :=
    ⟨rfl, hsame.2.1.trans hmem, hsame.2.2.1.trans htags, hsame.2.2.2.trans hev⟩
  obtain ⟨u0', hrun0, _⟩ := hans u0 hsame0
  have hag : Agree Cycle.Proof.S3Narrow.branchReads u0.regs u.regs := by
    change Agree Cycle.Proof.S3Narrow.branchReads s.regs u.regs
    rw [hsame.1]; exact hagree
  have hrel := actionRequires_run hq (fun _ hl => hl) u0 u hag rfl
  rw [hrun0] at hrel
  cases hrun : p u with
  | ok v' u' =>
    rw [hrun] at hrel
    have hv : v' = v := hrel.1.symm
    subst hv
    have hrm := hf u
    rw [hrun] at hrm
    change (u'.regs, u'.mem, u'.tags, u'.events) = (u.regs, u.mem, u.tags, u.events) at hrm
    exact ⟨u', hrun, congrArg Prod.fst hrm, congrArg (fun p => p.2.1) hrm,
      congrArg (fun p => p.2.2.1) hrm, congrArg (fun p => p.2.2.2) hrm⟩
  | error e u' =>
    rw [hrun] at hrel; exact hrel.elim

private theorem edscr_pipe_haltFields (r : Regs) :
    let w0 := IsaWitness.Std.Exception.edscrB r
    let w1 := IsaWitness.Std.Exception.edscrB (IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs r)
    _get_EDSCR_Type_HDE w1 = _get_EDSCR_Type_HDE w0 ∧
    _get_EDSCR_Type_TDA w1 = _get_EDSCR_Type_TDA w0 ∧
    _get_EDSCR_Type_STATUS w1 = _get_EDSCR_Type_STATUS w0 := by
  dsimp only
  have he : IsaWitness.Std.Exception.edscrB (IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs r) =
      Sail.BitVec.updateSubrange
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) 30 29
        (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2) := by
    unfold IsaWitness.Std.Exception.edscrB IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs
    simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
      RegMap.set_same]
    rfl
  rw [he]
  have h1 := hCfg.edscrHaltFields
    (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)
    (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)
  have h2 : _get_EDSCR_Type_HDE
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) =
      _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB r) ∧
      _get_EDSCR_Type_TDA (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) =
      _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB r) ∧
      _get_EDSCR_Type_STATUS (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) =
      _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB r) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · try unfold _get_EDSCR_Type_HDE
      try unfold _get_EDSCR_Type_TDA
      try unfold _get_EDSCR_Type_STATUS
      unfold _update_EDSCR_Type_PipeAdv Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
        Sail.BitVec.extractLsb
      ext i hi
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp_all <;> omega
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem s4_debugOff {s s4 : State}
    (hr : s4.regs = IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs s.regs)
    (hm : s4.mem = s.mem) (ht : s4.tags = s.tags) (he : s4.events = s.events)
    (h : Debug.Off s) : Debug.Off s4 := by
  have hag : Agree Cycle.Proof.S3Narrow.branchReads s.regs s4.regs := by
    rw [hr]; exact agree_s4Regs _ (by decide) s.regs
  obtain ⟨w, hedscr, hde, tda, st⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hread : EDSCR_read () s = .ok (IsaWitness.Std.Exception.edscrB s.regs) s :=
    IsaWitness.Std.Exception.edscr_read_run s
  rw [hread] at before
  have hw : IsaWitness.Std.Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  have hf := edscr_pipe_haltFields s.regs
  rw [← hr] at hf
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hedeccr4 : Debug.Answers (EDECCR_read ()) s4 0#32 := by
    have hO : Register.OSECCR_EL1.get s4.regs = Register.OSECCR_EL1.get s.regs := by rw [hr]; rfl
    rw [← hraw, ← hO]; exact hCfg.edeccr_answers s4
  have hspe4 : Debug.Answers (StatisticalProfilingEnabled ()) s4 false :=
    answers_of_branchReads (Cycle.Proof.S3Narrow.statisticalProfilingQuery ()) (sp_keep ())
      hag hm ht he h.speOff
  have hbrbe4 : Debug.Answers (BranchRecordAllowed s4.regs.PSTATE.EL) s4 false := by
    have hEL : s4.regs.PSTATE.EL = s.regs.PSTATE.EL := by rw [hr]; rfl
    rw [hEL]
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.branchRecordAllowedQuery _) (br_keep _)
      hag hm ht he h.brbeOff
  refine ⟨by rw [hr]; exact h.mdscr,
    ⟨⟨IsaWitness.Std.Exception.edscrB s4.regs, hCfg.edscr_answers s4,
      hf.1.trans (hw ▸ hde), hf.2.1.trans (hw ▸ tda),
      by rw [hf.2.2, hw]; exact st⟩,
     hedeccr4, by rw [hr]; exact h.noHalt.edecr⟩,
    hspe4, by rw [hr]; exact h.speIdle, hbrbe4⟩

private theorem s4_cfgAt {s s4 : State}
    (hr : s4.regs = IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs s.regs) (va : BitVec 64) :
    Translate.cfgAt s4 va = Translate.cfgAt s va := by
  have hag : Agree ArchFacts.translationControlLocs s.regs s4.regs := by
    rw [hr]; exact agree_s4Regs _ (by decide) s.regs
  exact IsaWitness.Std.ArchFacts.cfgAtControlLocal s s4 va hag

private theorem cfgAt_regime_s1_noRme {s : State} {va : BitVec 64} {c : Translate.Cfg}
    (h : Translate.cfgAt s va = some c) :
    Translate.runVal (TranslationRegime EL0) s = some c.regime ∧
    Translate.isV1Regime c.regime = true ∧
    Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s = some true ∧
    featureAt s.regs .FEAT_RME = false := by
  unfold Translate.cfgAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨reg, hreg, _, h1, s1, hs1, _, hs1ok, _, _, _, _, _, _, rme, hrme, _, hnoRme,
    _, _, _, _, hrest⟩ := h
  have hv1 : Translate.isV1Regime reg = true := by
    unfold Translate.need at h1; split at h1 <;> simp_all
  have hs1t : s1 = true := by
    unfold Translate.need at hs1ok; split at hs1ok <;> simp_all
  have hrf : rme = false := by
    unfold Translate.need at hnoRme; split at hnoRme <;> simp_all
  have hrc : reg = c.regime := by
    split at hrest
    · simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hmk⟩ := hrest
      simp only [pure, Option.some.injEq] at hmk; rw [← hmk.2]
    · simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hmk⟩ := hrest
      simp only [pure, Option.some.injEq] at hmk; rw [← hmk.2]
  subst hrc
  have hfr : featureAt s.regs .FEAT_RME = false := by
    unfold Translate.runVal HaveRME IsFeatureImplemented at hrme
    simp only [PreSail.readReg, readReg, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, Option.some.injEq] at hrme
    rw [← hrf, ← hrme]; rfl
  exact ⟨hreg, hv1, hs1t ▸ hs1, hfr⟩

private theorem currentSec_local {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs) (valid : SecurityEncodingValid s.regs) :
    CurrentSecurityState () s =
      .ok (IsaWitness.Std.Mem.security0 s.regs) (IsaWitness.Std.Mem.security0State s) := by
  unfold CurrentSecurityState
  have read : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  simp only [bind, EStateM.bind, read, hel]
  exact IsaWitness.Std.Mem.securityStateAtEL0_run s h32 valid

private theorem drawAccess_local (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

private theorem ifetchAcc_some_local {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs) :
    ∃ a, ifetchAcc s = some a ∧ a.el = EL0 ∧ a.ss = IsaWitness.Std.Mem.security0 s.regs ∧
      a.acctype = .AccessType_IFETCH ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false := by
  let t := bumpState 769 s
  let u := IsaWitness.Std.Mem.security0State t
  have ht : t.regs = s.regs := rfl
  have hu : u.regs = s.regs := by
    change (IsaWitness.Std.Mem.security0State t).regs = _
    rw [IsaWitness.Std.Mem.security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok (IsaWitness.Std.Mem.security0 s.regs) u := by
    rw [IsaWitness.Std.Mem.securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (IsaWitness.Std.Mem.mpamIFetch0 s.regs)
        (skipState (IsaWitness.Std.Mem.mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel,
      IsaWitness.Std.Mem.genMpamIFetch_run _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess_local (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  unfold ifetchAcc Translate.runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s4_inScope {s s4 : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hr : s4.regs = IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs s.regs)
    (hm : s4.mem = s.mem)
    (hUser : Debug.UserCtx s) (hOff4 : Debug.Off s4)
    (hAcc : ifetchAcc s = some acc)
    (inScope : Translate.InScope s s.regs._PC acc c) :
    ∃ acc4, ifetchAcc s4 = some acc4 ∧
      Translate.accessOf acc4 true = Translate.accessOf acc true ∧
      Translate.InScope s4 s4.regs._PC acc4 c := by
  have hEL : s4.regs.PSTATE.EL = EL0 := by rw [hr]; exact hUser.el0
  have h32 : IsaWitness.Std.Regime.noAArch32Above s4.regs := by rw [hr]; exact hUser.noAArch32Above
  have h64 : featureAt s4.regs .FEAT_AA64EL0 = true := by rw [hr]; exact hUser.aa64el0
  have hRW : s4.regs.PSTATE.nRW = 0#1 := by rw [hr]; exact hUser.aarch64
  have hSec : SecurityEncodingValid s4.regs := by rw [hr]; exact hUser.securityEncoding
  have hPC : s4.regs._PC = s.regs._PC := by rw [hr]; rfl
  have hMemOf : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hm]
  have hUser4 : Debug.UserCtx s4 :=
    ⟨hEL, hRW, h32, hSec, h64, by rw [hr]; exact hUser.pmuCounters⟩
  have hCS0 : Translate.runVal (CurrentSecurityState ()) s =
      some (IsaWitness.Std.Mem.security0 s.regs) := by
    unfold Translate.runVal
    rw [currentSec_local hUser.el0 hUser.noAArch32Above hUser.securityEncoding]
  have hNS : IsaWitness.Std.Mem.security0 s.regs = .SS_NonSecure := by
    have h1 := hCS0.symm.trans inScope.curSS
    exact (Option.some.inj h1).trans inScope.nonsecure
  have hNS4 : IsaWitness.Std.Mem.security0 s4.regs = .SS_NonSecure := by
    have hF : s4.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hr]; rfl
    have hS : Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get s.regs := by rw [hr]; rfl
    have hEq : IsaWitness.Std.Mem.security0 s4.regs =
        IsaWitness.Std.Mem.security0 s.regs := by
      rw [hr]; rfl
    exact hEq.trans hNS
  obtain ⟨acc4, hacc4, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩ :=
    ifetchAcc_some_local hEL h32 h64 hRW hSec
  obtain ⟨a4, t4, _, ha4, -, hfa4, -, htx4⟩ := IsaWitness.Std.UserView.ifetchAcc_run hacc4
  subst ha4
  obtain ⟨a0, _, _, ha0, -, hfa0, -, -⟩ := IsaWitness.Std.UserView.ifetchAcc_run hAcc
  subst ha0
  have hAccEq : Translate.accessOf a4 true = Translate.accessOf a0 true := hfa4.trans hfa0.symm
  have hFlds : a4.el = EL0 ∧ a4.ss = .SS_NonSecure ∧ a4.acctype = .AccessType_IFETCH ∧
      a4.nonfault = false ∧ a4.firstfault = false ∧ a4.ls64 = false ∧
      a4.tagaccess = false ∧ a4.a32lsmd = false :=
    ⟨hf1, hf2.trans hNS4, hf3, hf4, hf5, hf6, hf7, hf8⟩
  have hCfg4 : Translate.cfgAt s4 s4.regs._PC = some c := by
    rw [hPC]; exact (s4_cfgAt hr _).trans inScope.cfg
  have ⟨_, _, hS1gpr, hNoRme4⟩ := cfgAt_regime_s1_noRme hCfg4
  have hS1 : Translate.runVal (AArch64_S1Enabled c.regime a4.acctype) s4 = some true := by
    rw [hFlds.2.2.1]
    have hEq : AArch64_S1Enabled c.regime .AccessType_IFETCH =
        AArch64_S1Enabled c.regime .AccessType_GPR := by cases c.regime <;> rfl
    rw [hEq]; exact hS1gpr
  have hCS4 : Translate.runVal (CurrentSecurityState ()) s4 = some a4.ss := by
    rw [hFlds.2.1, ← hNS4]; unfold Translate.runVal
    rw [currentSec_local hEL h32 hSec]
  refine ⟨a4, hacc4, hAccEq, {
    cfg := hCfg4
    el0 := hFlds.1
    nonsecure := hFlds.2.1
    kind := Or.inr (Or.inl hFlds.2.2.1)
    plain := ⟨htx4, hFlds.2.2.2.1, hFlds.2.2.2.2.1, hFlds.2.2.2.2.2.1,
      hFlds.2.2.2.2.2.2.1, hFlds.2.2.2.2.2.2.2⟩
    s1on := hS1
    execEL0 := hEL
    aarch64 := hRW
    aa64el0 := h64
    noA32 := h32
    curSS := hCS4
    noSPE := hOff4.speIdle
    debugQuiet := S3MemHelpers.el0_scope_debug_pf hUser4 hOff4 hNoRme4 hNS4
    descMem := by rw [hMemOf, hAccEq, hPC, hm]; exact inScope.descMem
  }⟩

private theorem s4_memPremises {s s4 : State} {c : Translate.Cfg}
    (hr : s4.regs = IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs s.regs)
    (hEL : s.regs.PSTATE.EL = EL0) (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (hCfg : Translate.cfgAt s s.regs._PC = some c)
    (hCfg4 : Translate.cfgAt s4 s4.regs._PC = some c)
    (mp : Mem.Store.MemPremises s) : Mem.Store.MemPremises s4 := by
  have ⟨hReg, hv1, _, _⟩ := cfgAt_regime_s1_noRme hCfg
  have ⟨hReg4, _, _, _⟩ := cfgAt_regime_s1_noRme hCfg4
  have hEL4 : s4.regs.PSTATE.EL = EL0 := by rw [hr]; exact hEL
  have h324 : IsaWitness.Std.Regime.noAArch32Above s4.regs := by rw [hr]; exact h32
  have hA := S3MemHelpers.alignmentEnforced_of_regime_pf hEL h32 hv1 hReg
  have hA4 := S3MemHelpers.alignmentEnforced_of_regime_pf hEL4 h324 hv1 hReg4
  have hS2 : Register.SCTLR_EL2.get s4.regs = Register.SCTLR_EL2.get s.regs := by rw [hr]; rfl
  have hS1 : Register.SCTLR_EL1.get s4.regs = Register.SCTLR_EL1.get s.regs := by rw [hr]; rfl
  refine ⟨by rw [hr]; exact mp.lse2, by rw [hr]; exact mp.noMTE2, ?_⟩
  rw [hA4, hS2, hS1, ← hA]
  exact mp.noAlignCheck

private theorem s4_userReadyCycle {s s4 : State}
    (hr : s4.regs = IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs s.regs)
    (hm : s4.mem = s.mem) (ht : s4.tags = s.tags) (he : s4.events = s.events)
    (hR : UserReadyCycle s) : UserReadyCycle s4 := by
  have hB32 : ∀ k, k ≠ ._EDSCR → s4.regs.bank_BitVec_32 k = s.regs.bank_BitVec_32 k := by
    intro k hk; rw [hr]; unfold IsaWitness.ModelIface.Arch.S3ReachEsb.s4Regs
    simp only [RegMap.set, hk, ↓reduceIte]
  have hf := edscr_pipe_haltFields s.regs
  rw [← hr] at hf
  have hEdFields :
      _get_EDSCR_Type_HDE (Register._EDSCR.get s4.regs) =
        _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) ∧
      _get_EDSCR_Type_TDA (Register._EDSCR.get s4.regs) =
        _get_EDSCR_Type_TDA (Register._EDSCR.get s.regs) ∧
      _get_EDSCR_Type_STATUS (Register._EDSCR.get s4.regs) =
        _get_EDSCR_Type_STATUS (Register._EDSCR.get s.regs) := by
    have ha := hCfg.edscrHaltFields (Register._EDSCR.get s4.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s4.regs) 29 2)
    have hb := hCfg.edscrHaltFields (Register._EDSCR.get s.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
    exact ⟨ha.1.symm.trans (hf.1.trans hb.1), ha.2.1.symm.trans (hf.2.1.trans hb.2.1),
      ha.2.2.symm.trans (hf.2.2.trans hb.2.2)⟩
  have hKmc : KernelMaintainedCfg s4.regs := by
    have hA : kernelMaintainedCfgAtoms.Holds s4.regs := by
      intro a ha
      have h0 := hR.cfg.software.atoms a ha
      simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals try (rw [hr]; exact h0)
      · have h14 : BitVec.extractLsb' 14 1 (s4.regs.bank_BitVec_32 ._EDSCR) =
            BitVec.extractLsb' 14 1 (s.regs.bank_BitVec_32 ._EDSCR) := hEdFields.1
        simp only [Atom.holds, beq_iff_eq] at h0 ⊢; exact h14.trans h0
      · have h21 : BitVec.extractLsb' 21 1 (s4.regs.bank_BitVec_32 ._EDSCR) =
            BitVec.extractLsb' 21 1 (s.regs.bank_BitVec_32 ._EDSCR) := hEdFields.2.1
        simp only [Atom.holds, beq_iff_eq] at h0 ⊢; exact h21.trans h0
    have hEd : (Atom.sys32 ._EDSCR 0 6 1#6).holds s4.regs = true ∨
        (Atom.sys32 ._EDSCR 0 6 2#6).holds s4.regs = true := by
      have hst' : BitVec.extractLsb' 0 6 (s4.regs.bank_BitVec_32 ._EDSCR) =
          BitVec.extractLsb' 0 6 (s.regs.bank_BitVec_32 ._EDSCR) := hEdFields.2.2
      rcases hR.cfg.software.edscrNonDebug with h1 | h2
      · left; simp only [Atom.holds, beq_iff_eq] at h1 ⊢; exact hst'.trans h1
      · right; simp only [Atom.holds, beq_iff_eq] at h2 ⊢; exact hst'.trans h2
    exact {
      atoms := hA
      edscrNonDebug := hEd
      mair := by rw [hr]; exact hR.cfg.software.mair
      e0pd1 := by rw [hr]; exact hR.cfg.software.e0pd1
    }
  have hCen : CensusReady s4.regs := {
    debugResources := by rw [hr]; exact hR.census.debugResources
    pmuCounters := by rw [hr]; exact hR.census.pmuCounters
    paMax := by rw [hr]; exact hR.census.paMax
    zeroBlock := by rw [hr]; exact hR.census.zeroBlock
    brbeRecords := by rw [hr]; exact hR.census.brbeRecords
    rmeDependencies := by rw [hr]; exact hR.census.rmeDependencies
    encoding := {
      res0Walk := by rw [hr]; exact hR.census.encoding.res0Walk
      mairEncodings := by rw [hr]; exact hR.census.encoding.mairEncodings
      gptConfig := by rw [hr]; exact hR.census.encoding.gptConfig
      realmEL2 := by rw [hr]; exact hR.census.encoding.realmEL2
    }
  }
  exact {
    el0 := by rw [hr]; exact hR.el0
    aarch64 := by rw [hr]; exact hR.aarch64
    aa64el0 := by rw [hr]; exact hR.aa64el0
    noAArch32Above := by rw [hr]; exact hR.noAArch32Above
    implementationParameters := by rw [hr]; exact hR.implementationParameters
    securityEncoding := by rw [hr]; exact hR.securityEncoding
    census := hCen
    seeClean := by rw [hr]; exact hR.seeClean
    noTx := by rw [hr]; exact hR.noTx
    cfg := {
      software := hKmc
      debugOff := s4_debugOff hr hm ht he hR.cfg.debugOff
      catchQuiet := by unfold Exception.CatchQuiet; rw [hr]; exact hR.cfg.catchQuiet
      cycleReady := ⟨by rw [hr]; exact hR.cfg.cycleReady.1, by
        change s4.regs.bank_BitVec_32 .EDESR = 0#32
        rw [hB32 .EDESR (by decide)]
        exact hR.cfg.cycleReady.2⟩
    }
  }

/-- From `s4_fetchInstr_stmt` + `ReachExec`, extracts the fetched alternative and transports
the five ESB registers from `s` to `sX`. -/
theorem reachExec_esb_word_pf (hS4 : s4_fetchInstr_stmt)
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hReady : UserReadyCycle s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hAcc : ifetchAcc s = some acc) (hTr : FetchTranslationOutcome s s.regs._PC c acc)
    (hIL : s.regs.PSTATE.IL = 0#1)
    (hRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = [])
    (hBtt : BttNotReset s.regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧
        w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ∧
    sX.regs.PSTATE.A = s.regs.PSTATE.A ∧
    sX.regs.FeatureImpl = s.regs.FeatureImpl ∧
    Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs ∧
    Register.HCR_EL2.get sX.regs = Register.HCR_EL2.get s.regs ∧
    _get_EDSCR_Type_INTdis (Register._EDSCR.get sX.regs) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) := by
  have hUser : Debug.UserCtx s :=
    ⟨hReady.el0, hReady.aarch64, hReady.noAArch32Above,
     hReady.securityEncoding, hReady.aa64el0, hReady.census.pmuCounters⟩
  have hNoTme : featureAt s.regs .FEAT_TME = false := hSync.2.1
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hr4, hm4, ht4, he4⟩ :=
    IsaWitness.ModelIface.Arch.S3ReachEsb.reachFetch_s4_rel_pf
      hUser hNoTme hReady.cfg.cycleReady.2 hBtt hRF
  have hReady4 := s4_userReadyCycle hr4 hm4 ht4 he4 hReady
  have hSync4 : CycleSynchronousEntryConfig s4.regs := by rw [hr4]; exact hSync
  have hPC4 : s4.regs._PC = s.regs._PC := by rw [hr4]; rfl
  have hMemOf4 : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hm4]
  have hInScope : Translate.InScope s s.regs._PC acc c := by
    cases hTr with
    | mapped ins _ _ => exact ins
    | fault _ _ ins _ _ => exact ins
  obtain ⟨acc4, hAcc4, hAccEq, hInScope4⟩ :=
    s4_inScope hr4 hm4 hUser hReady4.cfg.debugOff hAcc hInScope
  have hTr4 : FetchTranslationOutcome s4 s4.regs._PC c acc4 := by
    cases hTr with
    | mapped _ mp allOk =>
      exact .mapped hInScope4
        (s4_memPremises hr4 hReady.el0 hReady.noAArch32Above hInScope.cfg hInScope4.cfg mp)
        (by rw [hMemOf4, hAccEq, hPC4, hm4]; exact allOk)
    | fault k lvl _ mp allFault =>
      exact .fault k lvl hInScope4
        (s4_memPremises hr4 hReady.el0 hReady.noAArch32Above hInScope.cfg hInScope4.cfg mp)
        (by rw [hMemOf4, hAccEq, hPC4]; exact allFault)
  have hIL4 : s4.regs.PSTATE.IL = 0#1 := by rw [hr4]; exact hIL
  have hRes4 : (Translate.translate c (Translate.memOf s4) (Translate.accessOf acc4 true)
      s4.regs._PC).residuals = [] := by rw [hMemOf4, hAccEq, hPC4]; exact hRes
  obtain ⟨hOut4, _⟩ := hS4 s4 c acc4 hReady4 hSync4 hAcc4 hTr4 hIL4 hRes4
  rw [hPC4] at hOut4
  cases hOut4 with
  | exc cls t hrun _ _ =>
    rw [hrun] at hFetch; cases hFetch
  | ok w' t hrun _ halt _ _ =>
    have hwEq : w = w' := (Prod.mk.inj (EStateM.Result.ok.inj (hFetch.symm.trans hrun)).1).2
    rw [hMemOf4, hAccEq] at halt
    obtain ⟨alt, hmAlt, pa, attrs, nG, gp, hok, _, hw', _⟩ := halt
    rw [hm4] at hw'
    have hEq := IsaWitness.ModelIface.Arch.S3ReachEsb.reachExec_esb_eq_pf
      hUser hNoTme hReady.cfg.cycleReady.2 hBtt ⟨s4, hRF, hFetch, hMid⟩
    exact ⟨⟨alt, hmAlt, pa, attrs, nG, gp, hok, hwEq.trans hw'⟩, hEq⟩

end IsaWitness.ModelIface.Step.S3ReachEsb
