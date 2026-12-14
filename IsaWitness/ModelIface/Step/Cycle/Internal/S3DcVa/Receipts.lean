/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Trap
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private def rmteP (s : State) := (s.regs, s.mem, s.tags, s.events)

source_projection_frame securityAt_rmte : fun (el : BitVec 2) => SecurityStateAtEL el using rmteP

private theorem catchQuiet_of_off {s t : State} (hOff : Debug.Off s) (hr : t.regs = s.regs) :
    CatchQuiet t := by
  obtain ⟨u, hrun, _⟩ := hOff.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  have heq : Sail.BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) = 0#32 :=
    (EStateM.Result.ok.inj hrun).1
  unfold CatchQuiet
  rw [hr]
  have hup : ∀ (a b : BitVec 32), BitVec.updateSubrange' a 0 32 b = b := by
    intro a b; ext i; simp [BitVec.updateSubrange']
  have heq' : BitVec.updateSubrange' (s.regs.bank_BitVec_32 ._EDECCR) 0 32
      (BitVec.extractLsb' 0 32 (s.regs.bank_BitVec_64 .OSECCR_EL1)) = 0#32 := by
    simpa [Register.OSECCR_EL1, Register._EDECCR, Regs.ref_BitVec_64, Regs.ref_BitVec_32,
      Sail.BitVec.updateSubrange, BitVec.slice] using heq
  rw [hup] at heq'
  exact heq'

private theorem el2Enabled_eq_el2At (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (el2Enabled s).1 = SimdAccess.el2At s.regs := by
  have h1 := IsaWitness.Std.Mem.el2_run s.regs h32 h64 s rfl
  have h2 := el2Enabled_run s
  rw [h1] at h2
  exact (EStateM.Result.ok.inj h2).1.symm

private theorem haveEL_of_el2At {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, h.1, Bool.true_or]

private theorem entryCtx_of_regs {s before : State}
    (hUser : Debug.UserCtx s) (hOff : Debug.Off s)
    (hNoRme : featureAt s.regs .FEAT_RME = false)
    (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hr : before.regs = s.regs)
    (target : BitVec 2) (ht12 : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At s.regs = true)) :
    Iesb.EntryCtx target before := by
  have hne0 : target ≠ EL0 := by rcases ht12 with rfl | ⟨rfl, _⟩ <;> decide
  have hno32 : noAArch32Above before.regs := hr ▸ hUser.noAArch32Above
  have hELavail : haveEL before.regs target = true := by
    rw [hr]
    rcases ht12 with rfl | ⟨rfl, hel2⟩
    · rfl
    · exact haveEL_of_el2At hel2
  have hEn2 : target = EL2 → (el2Enabled before).1 = true := by
    intro h2
    rcases ht12 with h1 | ⟨_, hel2⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · rw [el2Enabled_eq_el2At before hno32 (hr ▸ hUser.aa64el0), hr]; exact hel2
  refine ⟨?_, ?_, ?_, hne0, hr ▸ hUser.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [Regime.haveEL_run, hELavail]
  · have hfr := IsaWitness.Std.Translate.Proof.elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, hfr.1, hfr.2.1, hfr.2.2.2.2.2.2, hfr.2.2.1⟩
    rw [elUsing_run _ _ hne0, elUsing_false _ _ hno32 hne0]
  · rw [hr, hUser.el0]; exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [IsaWitness.Std.halted_run, hr, UserView.haltedAt_of_off hOff]
  · exact Or.inl (by
      unfold HaveTME
      change IsFeatureImplemented .FEAT_TME before = .ok false before
      rw [feature_run, hr, hNoTme])
  · obtain ⟨val, fin, hran⟩ := securityAtEL_noRme_ok target before (hr ▸ hNoRme) hno32 hEn2
    have hfr := securityAt_rmte target before
    rw [hran] at hfr
    change (fin.regs, fin.mem, fin.tags, fin.events) =
      (before.regs, before.mem, before.tags, before.events) at hfr
    exact ⟨val, fin, hran, congrArg (·.1) hfr, congrArg (·.2.1) hfr,
      congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩

private theorem trapSyndrome_pavalid (w : BitVec 32) (s : State) :
    ∃ rec t, AArch64_SystemAccessTrapSyndrome w 24 s = .ok rec t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
      rec.exceptype = .Exception_SystemRegisterTrap ∧ rec.pavalid = false := by
  unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trap24_lead_pa (target : BitVec 2) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target 24) s (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := Regime.haveEL_run target s
    rw [available] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true; simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  have passed : ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" t =
      .ok () t := rfl
  refine lr_keep same ⟨t, passed, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  have hpc : ThisInstrAddr 64 u = .ok s.regs._PC u := by
    unfold ThisInstrAddr
    have hass : ArmFull.assert true "sail-inputs/03-v8_base.sail:7754.45-7754.46" u =
        .ok () u := rfl
    simp only [show (64 == 64) = true from rfl, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg_apply, hass]
    have hpc0 : BitVec.castWidth (Sail.BitVec.extractLsb (Register._PC.get u.regs)
        (Int.toNatChecked (↑(64 : Nat) - 1)) 0) = s.regs._PC := by
      have hr : Register._PC.get u.regs = s.regs._PC := by rw [stable.1]; rfl
      rw [hr]
      change BitVec.castWidth (BitVec.extractLsb 63 0 s.regs._PC) = s.regs._PC
      ext i hi
      simp [BitVec.castWidth, BitVec.getLsbD_eq_getElem hi]
    rw [hpc0]
  refine lr_keep stable ⟨u, hpc, rfl, rfl, rfl, rfl⟩ fun v afterPC => ?_
  have hw : ThisInstr () v = .ok (Register.«__ThisInstr».get s.regs) v := by
    unfold ThisInstr; simp only [PreSail.readReg_apply]; rw [afterPC.1]
  refine lr_keep afterPC ⟨v, hw, rfl, rfl, rfl, rfl⟩ fun u stable => ?_
  obtain ⟨record, u', hrun, hr, hm, ht, he, hkind, hpa⟩ :=
    trapSyndrome_pavalid (Register.«__ThisInstr».get s.regs) u
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 24)
    (v := record) stable ⟨u', hrun, hr, hm, ht, he⟩ fun before _ => ?_
  exact lead_refl (AArch64_TakeException target record s.regs._PC 0) before _
    ⟨record, hkind, hpa, rfl⟩

theorem dataAbort_receipt_pf (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX u before : State} (hI : ExecInvW W sX u)
    (va : BitVec 64) (fault : FaultRecord)
    (hShape : Exception.TranslationFaultShape fault)
    (hData : (fault.access.acctype == .AccessType_IFETCH) = false)
    (hbr : before.regs = u.regs) (_hbt : before.tags = u.tags) :
    ∃ final mid el rec off,
      AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
      (el = 1#2 ∨ el = 2#2) ∧
      (el = EL2 → SimdAccess.el2At u.regs = true) ∧
      final.regs.PSTATE.EL = el ∧
      mid.regs = before.regs ∧ mid.mem = before.mem ∧ mid.tags = before.tags ∧
      Receipt entrySub el rec before.regs._PC off mid final ∧
      (Exception.reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress) ∧
      final.regs.bank_BitVec_32 ._EDSCR = before.regs.bank_BitVec_32 ._EDSCR := by
  obtain ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoPfar : featureAt u.regs .FEAT_PFAR = false := hEF.1.1.2.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  have hUserB : Debug.UserCtx before :=
    ⟨by rw [hbr]; exact hCER.1.user.el0, by rw [hbr]; exact hCER.1.user.aarch64,
     by rw [hbr]; exact hCER.1.user.noAArch32Above,
     by rw [hbr]; exact hCER.1.user.securityEncoding,
     by rw [hbr]; exact hCER.1.user.aa64el0, by rw [hbr]; exact hCER.1.user.pmuCounters⟩
  have hL := dataAbort_handoff_with_record va fault before hUserB hShape hData
    (hbr ▸ hEF.1.2.2) (hbr ▸ hNoPfar)
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  let el := abortTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have hel12 : el = 1#2 ∨ el = 2#2 := by
    dsimp only [el]; unfold abortTarget; split; · exact Or.inr rfl
    · exact Or.inl rfl
  have hEl2 : el = EL2 → SimdAccess.el2At u.regs = true := by
    intro h2
    have hcond : (el2Enabled before).1 = true := by
      dsimp only [el] at h2; unfold abortTarget at h2
      split at h2
      · next hc => simp only [Bool.and_eq_true] at hc; exact hc.1
      · exact absurd h2 (by decide)
    rw [el2Enabled_eq_el2At before (hbr ▸ hCER.1.user.noAArch32Above)
      (hbr ▸ hCER.1.user.aa64el0), hbr] at hcond
    exact hcond
  have ht12 : el = 1#2 ∨ (el = 2#2 ∧ SimdAccess.el2At u.regs = true) :=
    hel12.elim Or.inl (fun h2 => Or.inr ⟨h2, hEl2 h2⟩)
  have hte : ∃ mid', (take_exception (some fault) : SailM Unit) mid = .ok () mid' ∧
      mid'.regs = mid.regs ∧ mid'.mem = mid.mem ∧ mid'.tags = mid.tags :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨mid', hteRun, hteR, hteM, hteT⟩ := hte
  have hRun2 : AArch64_Abort va fault before =
      AArch64_TakeException el rec before.regs._PC 0 mid' := by
    rw [hRun, hnext]
    show EStateM.bind (take_exception (some fault)) _ mid = _
    simp only [EStateM.bind, hteRun]; rfl
  have hmbR : mid'.regs = before.regs := hteR.trans hSame.1
  have hmr : mid'.regs = u.regs := hmbR.trans hbr
  have hCtx : Iesb.EntryCtx el mid' :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 hmr el ht12
  have hQuiet : CatchQuiet mid' := catchQuiet_of_off hCER.1.off hmr
  have hKind : EntryLivenessKind rec.exceptype := by
    rw [htype, entryLivenessKind_iff]; simp
  have hRecL : EntryLivenessRecord mid'.regs rec :=
    EntryLivenessRecord.intro hKind (fun _ => by rw [hmr]; rw [hEF.2]; intro h; cases h) hpa
  obtain ⟨final, hTaken⟩ := takeException_el0_taken el rec before.regs._PC 0 mid' hCtx hQuiet
    (hmr ▸ hCER.1.user.el0) (hmr ▸ hEF.1.1) hRecL
  have hS6Out := ((hS6 el hel12 rec before.regs._PC 0 mid' hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hTaken).2
  obtain ⟨el', rec', ret', off', hel', hcls, hEL', hRecM, hFar'⟩ := hS6Out
  have hObs := (takeException_observed el rec before.regs._PC 0 mid' hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hTaken
  have hEL : final.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
    rw [hPs]; dsimp only; unfold entryPState
    simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
  have helEq : el' = el := hEL'.symm.trans hEL
  subst helEq
  have hretEq : ret' = before.regs._PC := by
    obtain ⟨_, _, _, h1, _⟩ := hRecM
    obtain ⟨_, _, _, h2, _⟩ := hObs.2
    exact h1.symm.trans h2
  subst hretEq
  have hEdF : final.regs.bank_BitVec_32 ._EDSCR = before.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd el rec before.regs._PC 0 mid' final hel' hCtx hQuiet (hmr ▸ hNoBrbe) hTaken
    rwa [hmbR] at h1
  exact ⟨final, mid', el, rec', off', hRun2.trans hTaken, hel', hEl2, hEL',
    hmbR, hteM.trans hSame.2.1, hteT.trans hSame.2.2.1, hRecM, hFar', hEdF⟩

theorem sysTrap24_receipt_pf (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (target : BitVec 2)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    ∃ final mid rec,
      AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
      rec.exceptype = .Exception_SystemRegisterTrap ∧
      final.regs.PSTATE.EL = target ∧
      mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
      Receipt entrySub target rec u.regs._PC 0 mid final ∧
      final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
  have hEl2Eq : SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := el2At_of_execInvW hI
  obtain ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  have ht12 : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At u.regs = true) :=
    hT.elim Or.inl (fun ⟨h2, he2⟩ => Or.inr ⟨h2, hEl2Eq.trans he2⟩)
  have hel12 : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  have hne0 : target ≠ EL0 := by rcases hel12 with rfl | rfl <;> decide
  have hAvail : haveEL u.regs target = true := by
    rcases ht12 with rfl | ⟨rfl, hel2⟩
    · rfl
    · exact haveEL_of_el2At hel2
  have hL := trap24_lead_pa target u hCER.1.user.el0 hne0 hAvail
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  have hCtx : Iesb.EntryCtx target mid :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 hSame.1 target ht12
  have hQuiet : CatchQuiet mid := catchQuiet_of_off hCER.1.off hSame.1
  have hKind : EntryLivenessKind rec.exceptype := by
    rw [htype, entryLivenessKind_iff]; simp
  have hRecL : EntryLivenessRecord mid.regs rec :=
    EntryLivenessRecord.intro hKind (fun _ => by rw [hSame.1]; rw [hEF.2]; intro h; cases h) hpa
  obtain ⟨final, hTaken⟩ := takeException_el0_taken target rec u.regs._PC 0 mid hCtx hQuiet
    (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1) hRecL
  have hObs := (takeException_observed target rec u.regs._PC 0 mid hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hTaken
  have hEL : final.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
    rw [hPs]; dsimp only; unfold entryPState
    simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
  have hEdF : final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd target rec u.regs._PC 0 mid final hel12 hCtx hQuiet (hSame.1 ▸ hNoBrbe) hTaken
    rwa [hSame.1] at h1
  exact ⟨final, mid, rec, by rw [hRun, hnext, hTaken], htype, hEL,
    hSame.1, hSame.2.1, hSame.2.2.1, hObs.2, hEdF⟩

end IsaWitness.ModelIface.Step.S3DcVa
