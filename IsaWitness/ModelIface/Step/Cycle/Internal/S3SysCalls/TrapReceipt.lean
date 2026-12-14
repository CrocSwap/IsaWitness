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
# S3 SysCalls trap receipt for EC ∈ {0, 24} (D1029)

Generalizes `S3DcVa.sysTrap24_receipt_pf` to `ec = 0 ∨ ec = 24` so
`AArch64_UnallocatedSysRegAccess` (which uses `ec = 0` or `ec = 24`) and
`AArch64_SystemAccessTrap` (`ec = 24`) share one receipt theorem.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls

private theorem haveEL_of_el2At {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, h.1, Bool.true_or]

private theorem trapSyndrome024_pavalid (w : BitVec 32) (ec : Int)
    (hec : ec = 0 ∨ ec = 24) (s : State) :
    ∃ rec t, AArch64_SystemAccessTrapSyndrome w ec s = .ok rec t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
      (rec.exceptype = .Exception_Uncategorized ∨
       rec.exceptype = .Exception_SystemRegisterTrap) ∧
      rec.pavalid = false := by
  rcases hec with rfl | rfl
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl⟩
  · unfold AArch64_SystemAccessTrapSyndrome ExceptionSyndrome
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl⟩

private theorem trap024_lead_pa (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 24) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0)
    (available : Regime.haveEL s.regs target = true) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_Uncategorized ∨
       record.exceptype = .Exception_SystemRegisterTrap) ∧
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
    trapSyndrome024_pavalid (Register.«__ThisInstr».get s.regs) ec hec u
  refine lr_keep (x := AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) ec)
    (v := record) stable ⟨u', hrun, hr, hm, ht, he⟩ fun before _ => ?_
  exact lead_refl (AArch64_TakeException target record s.regs._PC 0) before _
    ⟨record, hkind, hpa, rfl⟩

theorem sysTrap024_receipt_pf (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    ∃ final mid rec,
      AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) final ∧
      Exception.reportsFar rec.exceptype = false ∧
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
  have hL := trap024_lead_pa target ec hec u hCER.1.user.el0 hne0 hAvail
  obtain ⟨next, mid, ⟨rec, htype, hpa, hnext⟩, hSame, hRun⟩ := hL
  have hCtx : Iesb.EntryCtx target mid :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 hSame.1 target ht12
  have hQuiet : CatchQuiet mid := catchQuiet_of_off hCER.1.off hSame.1
  have hKind : EntryLivenessKind rec.exceptype := by
    rcases htype with h | h <;> (rw [h, entryLivenessKind_iff]; simp)
  have hFar : Exception.reportsFar rec.exceptype = false := by
    rcases htype with h | h <;> (rw [h]; rfl)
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

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
