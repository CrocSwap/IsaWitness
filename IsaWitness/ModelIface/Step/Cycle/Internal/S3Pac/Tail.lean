/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Pac
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Body
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Profile
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacEntry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive (keeps_occ_draw)
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]

/-! ## Small run lemmas -/

theorem undefPriority_notHalted' (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndefPriority () s = .ok false s := by
  simp only [EL3SDDUndefPriority, IsaWitness.Std.halted_run, running, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]

theorem undef_notHalted' (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndef () s = .ok false s := by
  simp only [EL3SDDUndef, IsaWitness.Std.halted_run, running, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]

theorem stepOK_bind_notOk {α β : Type} {Is Iw E : State → Prop} {m : SailM α} {f : α → SailM β}
    {s : State} (hno : ∀ v t, m s ≠ .ok v t) (h : StepOK Is Iw E (m s)) :
    StepOK Is Iw E ((m >>= f) s) := by
  cases hm : m s with
  | ok v t => exact absurd hm (hno v t)
  | error e t =>
    rw [hm] at h
    have hb : (m >>= f) s = .error e t := by simp only [Bind.bind, EStateM.bind, hm]
    rw [hb]
    cases e <;> exact h

theorem trapPAC_notOk (el : BitVec 2) (t : State) (el0 : t.regs.PSTATE.EL = EL0)
    (upper : el ≠ EL0) (avail : haveEL t.regs el = true) : ∀ v t', TrapPACUse el t ≠ .ok v t' := by
  obtain ⟨_, before, ⟨rec, _, _, rfl⟩, _, hEq⟩ := pacTrap_handoff el t el0 upper avail
  intro v t' h
  exact takeException_noOk el rec t.regs._PC 0 before v t' (hEq.symm.trans h)

/-! ## The RC-only write -/

private theorem rc_ready_disjoint :
    ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs,
      ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem rc_execFrame_disjoint :
    ∀ k ∈ execFrameLocs,
      ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem rc_kmc_disjoint :
    ∀ k ∈ kmcLocs,
      ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem rc_translation_disjoint :
    ∀ k ∈ ArchFacts.translationControlLocs,
      ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem rc_entryRead_disjoint :
    ∀ k ∈ Exception.Iesb.entryReadLocs,
      ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false := by
  unfold Exception.Iesb.entryReadLocs
  decide +kernel

theorem execInvW_of_rcOnly
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)
    {W : Footprint} {sX u t : State} (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hI : ExecInvW W sX u)
    (hr : Register.RC.set (Register.RC.get u.regs) t.regs = u.regs)
    (hm : t.mem = u.mem) (htg : t.tags = u.tags) :
    ExecInvW W sX t := by
  let g : Regs → Regs := fun r => Register.RC.set (Register.RC.get t.regs) r
  have hfr : Footprint.Frames [.field .RC] g := fun r => by cases r; rfl
  have hgu : g u.regs = t.regs := by
    show Register.RC.set (Register.RC.get t.regs) u.regs = t.regs
    rw [← hr]
    generalize Register.RC.get u.regs = c
    generalize t.regs = r
    cases r; rfl
  have hBtt : BttNotReset (g u.regs) := by
    have hb := hI.1.1.1.1.btt
    simpa [BttNotReset, g, Register.RC] using hb
  have hCER : CycleExecReady { u with regs := g u.regs } :=
    IsaWitness.ModelIface.Step.S3ExecSet.cycleExecReady_frames_value_pf
      [.field .RC] g hfr u rc_ready_disjoint hBtt hI.1.1.1
  have hCERt : CycleExecReady t := by
    rw [hgu] at hCER
    exact hDA.cycleExecReady_sameRegs (s := { u with regs := t.regs }) rfl hCER
  have dis : ∀ {ls : List Loc},
      (∀ k ∈ ls, ∀ l ∈ ([Loc.field .RC] : List Loc), UserView.LocAlg.overlap k l = false) →
      Agree ls u.regs t.regs := fun hd k hk => by
    rw [← hgu]
    exact UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hfr (hd k hk) u.regs)
  have hEF : ExecFrame t.regs :=
    IsaWitness.ModelIface.Step.S3Profile.execFrame_of_agree (dis rc_execFrame_disjoint) hI.1.1.2.1
  have hKMC : KernelMaintainedCfg t.regs :=
    IsaWitness.ModelIface.Step.S3Profile.kmc_of_agree (dis rc_kmc_disjoint) hI.1.1.2.2.1
  have hIT : Register.ShouldAdvanceIT.get t.regs = false := by
    have h1 : t.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      rw [← hgu]; rfl
    exact h1.trans hI.1.1.2.2.2.1
  have hCfg : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va => by
    rw [← hI.1.1.2.2.2.2.1 va]
    have hreg : Translate.cfgAt t va = Translate.cfgAt { u with regs := t.regs } va :=
      (Translate.Proof.cfgAt_regs_only t { u with regs := t.regs } va rfl).symm
    rw [hreg]
    exact hCfgLocal u { u with regs := t.regs } va (dis rc_translation_disjoint)
  have hTI : Cycle.TakenInv sX t := by
    have hmo : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hm]
    obtain ⟨htag, hloc, hflag, hdom⟩ := hI.1.1.2.2.2.2.2
    exact ⟨htg.trans htag, fun a ha => hloc a (hm ▸ ha),
      fun va c acc hc d hd => hmo ▸ hflag va c acc hc d hd, fun a ha => hm ▸ hdom a ha⟩
  have hAgree : Agree Exception.Iesb.entryReadLocs sX.regs t.regs := fun k hk =>
    UserView.LocAlg.agreeAt_trans (hI.1.2 k hk) (dis rc_entryRead_disjoint k hk)
  have hRcRest : Footprint.restore [.field .RC] u.regs t.regs = u.regs := by
    simpa only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy, Register.RC] using hr
  have hRes : W.restore sX.regs t.regs = sX.regs :=
    hRM.restore_trans hWd _ _ _ hI.2
      (hRM.restore_frame_mono (by intro l hl; simp at hl; subst hl; exact hRC) hRcRest)
  exact ⟨⟨⟨hCERt, hEF, hKMC, hIT, hCfg, hTI⟩, hAgree⟩, hRes⟩

/-! ## Taken entries: EL2 PAC trap, PAC failure, EL3 PAC trap -/

theorem pacEntry12_taken
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX t : State} {E : State → Prop}
    (ht : ExecInvW W sX t)
    (hDone12 : PacEl12Done W sX E)
    {m : SailM Unit} {kind : Exception} {el : BitVec 2}
    (hKindCases : kind = .Exception_PACTrap ∨ kind = .Exception_PACFail)
    (hel : el = 1#2 ∨ el = 2#2) (hEl2 : el = EL2 → SimdAccess.el2At t.regs = true)
    (hLead : Lead m t (fun next => ∃ rec : ExceptionRecord, rec.exceptype = kind ∧
      rec.pavalid = false ∧ next = AArch64_TakeException el rec t.regs._PC 0)) :
    ∃ out, m t = .error (.User (.Error_ExceptionTaken ())) out ∧ E out := by
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hEq⟩ := hLead
  have ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := ht
  have hNoRme : featureAt t.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt before.regs .FEAT_BRBE = false := by
    rw [same.1]; exact hEF.1.1.2.2.2.2.2.2.1
  have ht12 : el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At t.regs = true) :=
    hel.elim Or.inl (fun h2 => Or.inr ⟨h2, hEl2 h2⟩)
  have hCtx : Iesb.EntryCtx el before :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 same.1 el ht12
  have hQuiet : CatchQuiet before := catchQuiet_of_off hCER.1.off same.1
  have hLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]
    rcases hKindCases with rfl | rfl <;> exact (entryLivenessKind_iff _).2 (by simp)
  have hRecL : EntryLivenessRecord before.regs rec :=
    EntryLivenessRecord.intro hLive (fun _ => by rw [same.1, hEF.2]; intro h; cases h) hNoPa
  obtain ⟨final, hRun⟩ := takeException_el0_taken el rec t.regs._PC 0 before hCtx hQuiet
    (same.1 ▸ hCER.1.user.el0) (same.1 ▸ hEF.1.1) hRecL
  have hObs := (takeException_observed el rec t.regs._PC 0 before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hRun
  have hEL : final.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
    rw [hPs]; dsimp only; unfold entryPState
    simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
  have hRec : Receipt entrySub el rec t.regs._PC 0 before final := hObs.2
  have hEdscr : final.regs.bank_BitVec_32 ._EDSCR = t.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd el rec t.regs._PC 0 before final hel hCtx hQuiet hNoBrbe hRun
    rw [h1, same.1]
  have hE : E final := hDone12 ht (hKind ▸ hKindCases) same.1 same.2.1 same.2.2.1 hel hEL hEl2
    hRec hEdscr
  exact ⟨final, hEq.trans hRun, hE⟩

theorem pacTrapEL2_taken
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX t : State} {E : State → Prop}
    (ht : ExecInvW W sX t) (hDone12 : PacEl12Done W sX E)
    (h2 : SimdAccess.el2At t.regs = true) :
    ∃ out, TrapPACUse EL2 t = .error (.User (.Error_ExceptionTaken ())) out ∧ E out := by
  have hU := ht.1.1.1.1.user
  have hav : haveEL t.regs EL2 = true := by
    rw [SimdAccess.haveEL2_eq t.regs hU.noAArch32Above]
    have h := h2; unfold SimdAccess.el2At at h; exact (Bool.and_eq_true_iff.mp h).1
  exact pacEntry12_taken hS6 hEd ht hDone12 (Or.inl rfl) (Or.inr rfl) (fun _ => h2)
    (pacTrap_handoff EL2 t hU.el0 (by decide) hav)

theorem pacFail_taken
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX t : State} {E : State → Prop}
    (ht : ExecInvW W sX t) (hDone12 : PacEl12Done W sX E) (code : BitVec 2) :
    ∃ out, AArch64_PACFailException code t = .error (.User (.Error_ExceptionTaken ())) out ∧
      E out := by
  have hU := ht.1.1.1.1.user
  have hel : undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 1#2 ∨
      undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 2#2 := by
    rw [undefTarget_eq]; split
    · exact .inr rfl
    · exact .inl rfl
  have hEl2 : undefTarget (Regime.el2Enabled t).1
      ((Register.HCR_EL2.get t.regs).getLsbD 27) = EL2 → SimdAccess.el2At t.regs = true := by
    intro h
    have h1 := undefTarget_el2 (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) h
    rwa [SimdAccess.el2EnabledSites t hU.noAArch32Above hU.aa64el0] at h1
  exact pacEntry12_taken hS6 hEd ht hDone12 (Or.inr rfl) hel hEl2
    (pacFail_handoff code t hU)

/-! ## The common keyed tail and the generic keyed-leaf lemma -/

def keyedTail (k2 k3 : Nat) (x : BitVec 64) (Enable : BitVec 1) (TrapEL2 TrapEL3 : Bool)
    (body : SailM (BitVec 64)) : SailM (BitVec 64) := do
  if ((Enable == 0#1) : Bool)
  then (pure (x))
  else
    (do
      let w__30 ← (( do
        if ((TrapEL3 : Bool) : Bool)
        then (do (EL3SDDUndefPriority ()))
        else (pure false) ) : SailM Bool )
      if (w__30 : Bool)
      then sailThrow ((.Error_Undefined ()))
      else
        (do
          if (TrapEL2 : Bool)
          then
            (do
              (TrapPACUse EL2)
              (undefined_bitvector_at (← occLabel k2) 64))
          else
            (do
              if (TrapEL3 : Bool)
              then
                (do
                  let w__33 ← (( do (EL3SDDUndef ()) ) : SailM Bool )
                  if (w__33 : Bool)
                  then sailThrow ((.Error_Undefined ()))
                  else
                    (do
                      (TrapPACUse EL3)
                      (undefined_bitvector_at (← occLabel k3) 64)))
              else
                (do body))))

theorem keyedTail_stepOK
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX t : State} {Iw E : State → Prop}
    (ht : ExecInvW W sX t)
    (hDone12 : PacEl12Done W sX E)
    (hEl3Cb : PacEl3Callback W sX Iw E)
    {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {tr2 tr3 : Bool} {body : SailM (BitVec 64)}
    (h2 : tr2 = true → SimdAccess.el2At t.regs = true)
    (h3 : tr3 = true → SimdAccess.hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1)
    (hBody : tr2 = false → tr3 = false → StepOK (ExecInvW W sX) Iw E (body t)) :
    StepOK (ExecInvW W sX) Iw E (keyedTail k2 k3 x en tr2 tr3 body t) := by
  have hU := ht.1.1.1.1.user
  have hHalt : haltedAt t.regs = false := haltedAt_of_off ht.1.1.1.1.off
  have hPri := undefPriority_notHalted' t hHalt
  have hUnd := undef_notHalted' t hHalt
  have trap2 (h : SimdAccess.el2At t.regs = true) :
      StepOK (ExecInvW W sX) Iw E
        ((TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t) := by
    obtain ⟨out, hrun, hDone⟩ := pacTrapEL2_taken hS6 hEd ht hDone12 h
    refine stepOK_bind_notOk (fun v t' e => by rw [hrun] at e; cases e) ?_
    rw [hrun]
    exact ⟨by simp [IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  have trap3 (h3a : SimdAccess.hasEL3 t.regs = true)
      (h3b : _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1) :
      StepOK (ExecInvW W sX) Iw E
        ((TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t) := by
    have hav : haveEL t.regs EL3 = true :=
      (SimdAccess.haveEL3_eq t.regs hU.noAArch32Above).trans h3a
    obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hEq⟩ :=
      pacTrap_handoff EL3 t hU.el0 (by decide) hav
    have hIb : ExecInvW W sX before := sI_same t before same.1 same.2.1 same.2.2.1 ht
    have hStep : StepOK (ExecInvW W sX) Iw E (TrapPACUse EL3 t) := by
      rw [hEq, ← same.1]
      exact hEl3Cb before rec hIb hKind (by rw [same.1]; exact h3a)
        (by rw [same.1]; exact h3b) hNoPa
    exact stepOK_bind_notOk (trapPAC_notOk EL3 t hU.el0 (by decide) hav) hStep
  by_cases hen : en = 0#1
  · subst hen
    have hrun : keyedTail k2 k3 x 0#1 tr2 tr3 body t = .ok x t := by
      simp only [keyedTail, beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
    rw [hrun]; exact ht
  · have hne : (en == 0#1) = false := beq_eq_false_iff_ne.2 hen
    cases tr2 <;> cases tr3
    · have hrun : keyedTail k2 k3 x en false false body t = body t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]
      rw [hrun]; exact hBody rfl rfl
    · obtain ⟨h3a, h3b⟩ := h3 rfl
      have hrun : keyedTail k2 k3 x en false true body t =
          (TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          hPri, hUnd]
      rw [hrun]; exact trap3 h3a h3b
    · have hrun : keyedTail k2 k3 x en true false body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]
      rw [hrun]; exact trap2 (h2 rfl)
    · have hrun : keyedTail k2 k3 x en true true body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri]
      rw [hrun]; exact trap2 (h2 rfl)

def KeyedPrefix (m : SailM (BitVec 64)) (u : State) (body : SailM (BitVec 64)) : Prop :=
  ∃ (k2 k3 : Nat) (x : BitVec 64) (en : BitVec 1) (tr2 tr3 : Bool) (t : State),
    m u = keyedTail k2 k3 x en tr2 tr3 body t ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
    (tr2 = true → SimdAccess.el2At u.regs = true) ∧
    (tr3 = true → SimdAccess.hasEL3 u.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) = 0#1)

theorem stepOK_of_keyedPrefix
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : PacEl12Done W sX E) (hEl3Cb : PacEl3Callback W sX Iw E)
    {m body : SailM (BitVec 64)} (hK : KeyedPrefix m u body)
    (hBody : ∀ t, ExecInvW W sX t → t.regs = u.regs → StepOK (ExecInvW W sX) Iw E (body t)) :
    StepOK (ExecInvW W sX) Iw E (m u) := by
  obtain ⟨k2, k3, x, en, tr2, tr3, t, hrun, hr, hm, htg, h2, h3⟩ := hK
  have ht : ExecInvW W sX t := sI_same u t hr hm htg hI
  rw [hrun]
  exact keyedTail_stepOK hS6 hEd ht hDone12 hEl3Cb
    (fun h => by rw [hr]; exact h2 h) (fun h => by rw [hr]; exact h3 h)
    (fun _ _ => hBody t ht hr)

def pacKeyBits (k : PacKey) (r : Regs) : BitVec 128 :=
  match k with
  | .ia => Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get r) 63 0
  | .ib => Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get r) 63 0
  | .da => Sail.BitVec.extractLsb (Register.APDAKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APDAKeyLo_EL1.get r) 63 0
  | .db => Sail.BitVec.extractLsb (Register.APDBKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APDBKeyLo_EL1.get r) 63 0

def gaKeyBits (r : Regs) : BitVec 128 :=
  Sail.BitVec.extractLsb (Register.APGAKeyHi_EL1.get r) 63 0 +++
    Sail.BitVec.extractLsb (Register.APGAKeyLo_EL1.get r) 63 0

def pacKeyIsData : PacKey → Bool
  | .da | .db => true
  | .ia | .ib => false

def pacKeyNum : PacKey → BitVec 1
  | .ib | .db => 1#1
  | .ia | .da => 0#1

theorem stepOK_of_rcFramed
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)
    {α : Type} {W : Footprint} {sX t : State} {Iw E : State → Prop}
    (hWd : W.Pairwise Exception.Disj) (hRC : Loc.field .RC ∈ W) (ht : ExecInvW W sX t)
    {m : SailM α} (h : RcFramed m t) : StepOK (ExecInvW W sX) Iw E (m t) := by
  obtain ⟨v, t', hrun, hr, hm, htg⟩ := h
  rw [hrun]
  exact execInvW_of_rcOnly hCfgLocal hWd hRC ht hr hm htg

end IsaWitness.ModelIface.Step.S3Pac
