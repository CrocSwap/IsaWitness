/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof

@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-!
# S3 UserSysCallsT: `AArch64_SystemAccessTrap` Receipt for `ec = 7` (D1059)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

private theorem haveEL_of_el2At_u {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, h.1, Bool.true_or]

private theorem trapSyndrome7_pavalid (w : BitVec 32) (s : State)
    (hnrw : s.regs.PSTATE.nRW = 0#1) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ rec t, AArch64_SystemAccessTrapSyndrome w 7 s = .ok rec t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
      rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∧
      rec.pavalid = false := by
  let s1 := bumpState 2414 s
  obtain ⟨e0, he0⟩ : ∃ e, undefined_ExceptionRecord (nextLabel 2414 s) () s1 = .ok e s1 := ⟨_, rfl⟩
  have hEx : ∃ rec0 s2, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap s1 = .ok rec0 s2 ∧
      s2.regs = s1.regs ∧ s2.mem = s1.mem ∧ s2.tags = s1.tags ∧ s2.events = s1.events ∧
      rec0.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ rec0.pavalid = false := by
    unfold ExceptionSyndrome
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rec0, s2, hExRun, hr2, hm2, ht2, he2, hty0, hpa0⟩ := hEx
  let t1 := bumpState 725 s2
  let t2 := bumpState 726 t1
  obtain ⟨v1, h1⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 s2) 4 t1 = .ok v t1 := ⟨_, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 t1) 5 t2 = .ok v t2 := ⟨_, rfl⟩
  have hU32 : UsingAArch32 () t2 = .ok false t2 :=
    IsaWitness.Std.usingAArch32_run t2 (by change s2.regs.PSTATE.nRW = 0#1; rw [hr2]; exact hnrw)
      (by unfold featureAt; change featureAt s2.regs .FEAT_AA64EL0 = true
          unfold featureAt; rw [hr2]; exact haa64)
  have hCond : ∃ v, ConditionSyndrome () s2 = .ok v t2 := by
    unfold ConditionSyndrome
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      show bumpState 725 s2 = t1 from rfl, h1, show bumpState 726 t1 = t2 from rfl, h2,
      hU32, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨vCond, hCond⟩ := hCond
  have hSyn : AArch64_SystemAccessTrapSyndrome w 7 s =
      .ok { rec0 with syndrome := Sail.BitVec.updateSubrange rec0.syndrome 24 20 vCond } t2 := by
    unfold AArch64_SystemAccessTrapSyndrome
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      show bumpState 2414 s = s1 from rfl, he0]
    change (ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap >>= fun w__1 =>
      ConditionSyndrome () >>= fun w__2 =>
        pure { w__1 with syndrome := Sail.BitVec.updateSubrange w__1.syndrome 24 20 w__2 }) s1 = _
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hExRun, hCond]
  exact ⟨_, t2, hSyn, hr2, hm2, ht2, he2, hty0, hpa0⟩

private theorem trap7_lead_pa (target : BitVec 2) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (hnrw : s.regs.PSTATE.nRW = 0#1)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target 7) s (fun next => ∃ record,
      record.exceptype = .Exception_AdvSIMDFPAccessTrap ∧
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
  refine lr_keep stable ⟨u, hpc, rfl, rfl, rfl, rfl⟩ fun v stable2 => ?_
  have hti : ThisInstr () v = .ok (Register.«__ThisInstr».get s.regs) v := by
    unfold ThisInstr
    simp only [PreSail.readReg_apply, Register.«__ThisInstr», stable2.1]
  refine lr_keep stable2 ⟨v, hti, rfl, rfl, rfl, rfl⟩ fun w stable3 => ?_
  obtain ⟨record, mid, hsyn, hmr, hmm, hmt, hme, hty, hpa⟩ :=
    trapSyndrome7_pavalid (Register.«__ThisInstr».get s.regs) w
      (by rw [stable3.1]; exact hnrw)
      (by unfold featureAt; rw [stable3.1]; exact haa64)
  refine lr_keep stable3 ⟨mid, hsyn, hmr, hmm, hmt, hme⟩ fun x stable4 => ?_
  exact ⟨AArch64_TakeException target record s.regs._PC 0, x,
    ⟨record, hty, hpa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem el2At_of_execInvW_u {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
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

theorem sysTrap7_receipt_pf (hEd : EdscrPreserved12) {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) (target : BitVec 2)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    ∃ final mid rec,
      AArch64_SystemAccessTrap target 7 u = .error (.User (.Error_ExceptionTaken ())) final ∧
      Exception.reportsFar rec.exceptype = false ∧
      final.regs.PSTATE.EL = target ∧
      mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
      Receipt entrySub target rec u.regs._PC 0 mid final ∧
      final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
  have hEl2Eq : SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := el2At_of_execInvW_u hI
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
    · exact haveEL_of_el2At_u hel2
  have hL := trap7_lead_pa target u hCER.1.user.el0 hCER.1.user.aarch64
    hCER.1.user.aa64el0 hne0 hAvail
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  have hCtx : Iesb.EntryCtx target mid :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 hSame.1 target ht12
  have hQuiet : CatchQuiet mid := catchQuiet_of_off hCER.1.off hSame.1
  have hKind : EntryLivenessKind rec.exceptype := by
    rw [htype, entryLivenessKind_iff]; simp
  have hFar : Exception.reportsFar rec.exceptype = false := by rw [htype]; rfl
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
  exact ⟨final, mid, rec, by rw [hRun, hnext, hTaken], hFar, hEL,
    hSame.1, hSame.2.1, hSame.2.2.1, hObs.2, hEdF⟩

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
