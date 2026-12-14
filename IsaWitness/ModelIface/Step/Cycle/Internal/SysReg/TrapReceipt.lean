/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WrapRead
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WrapWrite
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.WrapRead

namespace IsaWitness.ModelIface.Step.SysReg.TrapReceipt
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
  [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]

private theorem haveEL_of_el2At {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl,
    show (EL2 == EL2) = true from rfl, Bool.false_eq_true, ↓reduceIte, h.1, Bool.true_or]

private theorem el2At_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := by
  have hA := hI.1.2
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

private theorem haveEL3_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    haveEL u.regs EL3 = haveEL sX.regs EL3 := by
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hI.1.2 (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold haveEL featureAt; simp only [hF]

private def excKindOfEc (ec : Int) : ArmFull.Exception :=
  if ec = 0 then .Exception_Uncategorized
  else if ec = 7 then .Exception_AdvSIMDFPAccessTrap
  else if ec = 24 then .Exception_SystemRegisterTrap
  else if ec = 25 then .Exception_SVEAccessTrap
  else .Exception_SMEAccessTrap

private theorem condSyndrome_ok (s : State) (hnrw : s.regs.PSTATE.nRW = 0#1)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ v t, ConditionSyndrome () s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  let t1 := bumpState 725 s
  let t2 := bumpState 726 t1
  obtain ⟨v1, h1⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 s) 4 t1 = .ok v t1 := ⟨_, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 t1) 5 t2 = .ok v t2 := ⟨_, rfl⟩
  have hU32 : UsingAArch32 () t2 = .ok false t2 :=
    IsaWitness.Std.usingAArch32_run t2 hnrw haa64
  have hC : ∃ v, ConditionSyndrome () s = .ok v t2 := by
    unfold ConditionSyndrome
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      show bumpState 725 s = t1 from rfl, h1, show bumpState 726 t1 = t2 from rfl, h2,
      hU32, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨v, hC⟩ := hC
  exact ⟨v, t2, hC, rfl, rfl, rfl, rfl⟩

private theorem trapSyndrome_pavalid (w : BitVec 32) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (hnrw : s.regs.PSTATE.nRW = 0#1) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ rec t, AArch64_SystemAccessTrapSyndrome w ec s = .ok rec t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
      rec.exceptype = excKindOfEc ec ∧ rec.pavalid = false := by
  rcases hec with rfl | rfl | rfl | rfl | rfl
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · let s1 := bumpState 2414 s
    obtain ⟨e0, he0⟩ : ∃ e, undefined_ExceptionRecord (nextLabel 2414 s) () s1 = .ok e s1 :=
      ⟨_, rfl⟩
    have hEx : ∃ rec0 s2, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap s1 = .ok rec0 s2 ∧
        s2.regs = s1.regs ∧ s2.mem = s1.mem ∧ s2.tags = s1.tags ∧ s2.events = s1.events ∧
        rec0.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ rec0.pavalid = false := by
      unfold ExceptionSyndrome; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rec0, s2, hExRun, hr2, hm2, ht2, he2, hty0, hpa0⟩ := hEx
    obtain ⟨vCond, t2, hCond, hrc, hmc, htc, hec'⟩ :=
      condSyndrome_ok s2 (by rw [hr2]; exact hnrw) (by unfold featureAt; rw [hr2]; exact haa64)
    have hSyn : AArch64_SystemAccessTrapSyndrome w 7 s =
        .ok { rec0 with syndrome := Sail.BitVec.updateSubrange rec0.syndrome 24 20 vCond } t2 := by
      unfold AArch64_SystemAccessTrapSyndrome
      simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
        show bumpState 2414 s = s1 from rfl, he0]
      change (ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap >>= fun w__1 =>
        ConditionSyndrome () >>= fun w__2 =>
          pure { w__1 with syndrome := Sail.BitVec.updateSubrange w__1.syndrome 24 20 w__2 }) s1 = _
      simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hExRun, hCond]
    exact ⟨_, t2, hSyn, hrc.trans hr2, hmc.trans hm2, htc.trans ht2, hec'.trans he2, hty0, hpa0⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome excKindOfEc
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trap_lead_pa (target : BitVec 2) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (el0 : s.regs.PSTATE.EL = EL0) (hnrw : s.regs.PSTATE.nRW = 0#1)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      record.exceptype = excKindOfEc ec ∧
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
      ext i hi; simp [BitVec.castWidth, BitVec.getLsbD_eq_getElem hi]
    rw [hpc0]
  refine lr_keep stable ⟨u, hpc, rfl, rfl, rfl, rfl⟩ fun v stable2 => ?_
  have hti : ThisInstr () v = .ok (Register.«__ThisInstr».get s.regs) v := by
    unfold ThisInstr; simp only [PreSail.readReg_apply, Register.«__ThisInstr», stable2.1]
  refine lr_keep stable2 ⟨v, hti, rfl, rfl, rfl, rfl⟩ fun w stable3 => ?_
  obtain ⟨record, mid, hsyn, hmr, hmm, hmt, hme, hty, hpa⟩ :=
    trapSyndrome_pavalid (Register.«__ThisInstr».get s.regs) ec w hec
      (by rw [stable3.1]; exact hnrw) (by unfold featureAt; rw [stable3.1]; exact haa64)
  refine lr_keep stable3 ⟨mid, hsyn, hmr, hmm, hmt, hme⟩ fun x stable4 => ?_
  exact ⟨AArch64_TakeException target record s.regs._PC 0, x,
    ⟨record, hty, hpa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem sysTrap12_receipt_pf (hEd : EdscrPreserved12) {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    ∃ final mid rec,
      AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) final ∧
      Exception.reportsFar rec.exceptype = false ∧
      final.regs.PSTATE.EL = target ∧
      mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
      Receipt entrySub target rec u.regs._PC 0 mid final ∧
      final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
  have hEl2Eq : SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := el2At_of_execInvW hI
  have hCER := hI.1.1.1; have hEF := hI.1.1.2.1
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
  have hL := trap_lead_pa target ec u hec hCER.1.user.el0 hCER.1.user.aarch64
    hCER.1.user.aa64el0 hne0 hAvail
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  have hCtx : Iesb.EntryCtx target mid :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 hSame.1 target ht12
  have hQuiet : CatchQuiet mid := catchQuiet_of_off hCER.1.off hSame.1
  have hNotT16 : mid.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hSame.1, hEF.2]; intro h; cases h
  have hFar : Exception.reportsFar rec.exceptype = false := by
    rw [htype]; rcases hec with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨final, hTaken⟩ :
      ∃ final, AArch64_TakeException target rec u.regs._PC 0 mid =
        .error (.User (.Error_ExceptionTaken ())) final := by
    rcases hec with rfl | rfl | rfl | rfl | rfl
    · have hK : EntryLivenessKind rec.exceptype := by
        rw [htype, entryLivenessKind_iff]; simp [excKindOfEc]
      exact takeException_el0_taken target rec u.regs._PC 0 mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1)
        (EntryLivenessRecord.intro hK (fun _ => hNotT16) hpa)
    · have hK : EntryLivenessKind rec.exceptype := by
        rw [htype, entryLivenessKind_iff]; simp [excKindOfEc]
      exact takeException_el0_taken target rec u.regs._PC 0 mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1)
        (EntryLivenessRecord.intro hK (fun _ => hNotT16) hpa)
    · have hK : EntryLivenessKind rec.exceptype := by
        rw [htype, entryLivenessKind_iff]; simp [excKindOfEc]
      exact takeException_el0_taken target rec u.regs._PC 0 mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1)
        (EntryLivenessRecord.intro hK (fun _ => hNotT16) hpa)
    · exact hSve.takeException_el0_taken_sveSme target rec u.regs._PC 0 mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1) hNotT16
        (Or.inl (by rw [htype]; rfl)) hpa
    · exact hSve.takeException_el0_taken_sveSme target rec u.regs._PC 0 mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hEF.1.1) hNotT16
        (Or.inr (Or.inl (by rw [htype]; rfl))) hpa
  have hObs := (takeException_observed target rec u.regs._PC 0 mid hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hTaken
  have hEL : final.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
    rw [hPs]; dsimp only; unfold entryPState
    simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
  have hEdF : final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd target rec u.regs._PC 0 mid final hel12 hCtx hQuiet (hSame.1 ▸ hNoBrbe) hTaken
    rwa [hSame.1] at h1
  exact ⟨final, mid, rec, by rw [hRun, hnext, hTaken], hFar, hEL,
    hSame.1, hSame.2.1, hSame.2.2.1, hObs.2, hEdF⟩

theorem sysTrap3_receipt_pf {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) (ec : Int)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (h3 : haveEL sX.regs EL3 = true) :
    ∃ final mid rec,
      AArch64_SystemAccessTrap 3#2 ec u = .error (.User (.Error_ExceptionTaken ())) final ∧
      Exception.reportsFar rec.exceptype = false ∧
      mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
      Receipt entrySub 3#2 rec u.regs._PC 0 mid final ∧
      Register._EDSCR.get final.regs = Register._EDSCR.get u.regs := by
  have h3u : haveEL u.regs EL3 = true := (haveEL3_of_execInvW hI).trans h3
  have hCER := hI.1.1.1; have hEF := hI.1.1.2.1
  have hNoTme : featureAt u.regs .FEAT_TME = false := hEF.1.2.1
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hL := trap_lead_pa 3#2 ec u hec hCER.1.user.el0 hCER.1.user.aarch64
    hCER.1.user.aa64el0 (by decide) h3u
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  have hNotT16 : mid.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hSame.1, hEF.2]; intro h; cases h
  have hFar : Exception.reportsFar rec.exceptype = false := by
    rw [htype]; rcases hec with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hKind : EntryLivenessKind rec.exceptype ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
      rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap := by
    rw [htype]
    rcases hec with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((entryLivenessKind_iff _).2 (by simp [excKindOfEc]))
    · exact Or.inl ((entryLivenessKind_iff _).2 (by simp [excKindOfEc]))
    · exact Or.inl ((entryLivenessKind_iff _).2 (by simp [excKindOfEc]))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hUserM : Debug.UserCtx mid := by
    have hU := hCER.1.user
    exact ⟨hSame.1 ▸ hU.el0, hSame.1 ▸ hU.aarch64, hSame.1 ▸ hU.noAArch32Above,
      hSame.1 ▸ hU.securityEncoding, hSame.1 ▸ hU.aa64el0, hSame.1 ▸ hU.pmuCounters⟩
  have hOffM : Debug.Off mid :=
    (sI_same u mid hSame.1 hSame.2.1 hSame.2.2.1 hI).1.1.1.1.off
  obtain ⟨final, hTaken, hRec, hEd⟩ := hEl3.el3_takeException_taken rec u.regs._PC 0 mid
    hUserM hOffM (hSame.1 ▸ hEF.1.1) (by unfold featureAt; rw [hSame.1]; exact hNoTme)
    (by unfold featureAt; rw [hSame.1]; exact hNoRme) hNotT16
    (by unfold haveEL featureAt; rw [hSame.1]; exact h3u) hKind hpa
  exact ⟨final, mid, rec, by rw [hRun, hnext, hTaken], hFar,
    hSame.1, hSame.2.1, hSame.2.2.1, hRec, by rwa [hSame.1] at hEd⟩

private theorem skipState_rmt (l : List Nat) (s : State) :
    (skipState l s).regs = s.regs ∧ (skipState l s).mem = s.mem ∧
      (skipState l s).tags = s.tags := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih => exact ih (bumpState a s)

theorem pmuMask_ps {W : Footprint} {sX : State} : Ps W sX (PMUCounterMask ()) := by
  intro s hs
  have hU := hs.1.1.1.1.user
  obtain ⟨m, hrun⟩ := IsaWitness.Std.SysTable.pmuMask_run s
    hU.el0 hU.aarch64 hU.noAArch32Above hU.aa64el0 hU.pmuCounters
  have hrmt := skipState_rmt (IsaWitness.Std.SysTable.pmuMaskSites s.regs) s
  exact ⟨m, skipState (IsaWitness.Std.SysTable.pmuMaskSites s.regs) s, hrun,
    hrmt.1, hrmt.2.1, hrmt.2.2⟩

theorem pmuMask_pwW {sX : State} : PwW sX (PMUCounterMask ()) := by
  intro s hs
  have hU := hs.1.1.user
  obtain ⟨m, hrun⟩ := IsaWitness.Std.SysTable.pmuMask_run s
    hU.el0 hU.aarch64 hU.noAArch32Above hU.aa64el0 hU.pmuCounters
  have hrmt := skipState_rmt (IsaWitness.Std.SysTable.pmuMaskSites s.regs) s
  exact ⟨m, skipState (IsaWitness.Std.SysTable.pmuMaskSites s.regs) s, hrun,
    hrmt.1, hrmt.2.1, hrmt.2.2⟩

theorem pmuAcc_pwW {sX : State} : PwW sX (AArch64_GetNumEventCountersAccessible ()) := by
  intro s hs
  have hU := hs.1.1.user
  obtain ⟨n, hrun, _⟩ := IsaWitness.Std.SysTable.pmuAccessible s
    hU.el0 hU.noAArch32Above hU.aa64el0 hU.pmuCounters
  have hrmt := skipState_rmt (IsaWitness.Std.SysTable.pmuAccessibleSites s.regs) s
  exact ⟨n, skipState (IsaWitness.Std.SysTable.pmuAccessibleSites s.regs) s, hrun,
    hrmt.1, hrmt.2.1, hrmt.2.2⟩

/-- Retain the actual exception entry for both vector access and scalar system traps. -/
theorem trap_entry (target : BitVec 2) (ec : Int) (s : State)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
    (ready : CycleExecReady s) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    ∃ mid rec, Drive.Same s mid ∧ rec.pavalid = false ∧
      (EntryLivenessKind rec.exceptype ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
        rec.exceptype = .Exception_SMEAccessTrap) ∧
      AArch64_SystemAccessTrap target ec s =
        AArch64_TakeException target rec s.regs._PC 0 mid := by
  have user := ready.1.user
  obtain ⟨_, mid, ⟨rec, kind, pa, rfl⟩, same, run⟩ :=
    trap_lead_pa target ec s hec user.el0 user.aarch64 user.aa64el0 upper available
  refine ⟨mid, rec, same, pa, ?_, run⟩
  rw [kind, entryLivenessKind_iff]
  rcases hec with rfl | rfl | rfl | rfl | rfl <;> simp [excKindOfEc]

end IsaWitness.ModelIface.Step.SysReg.TrapReceipt
