/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3CallSub
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SvcTrapEntry
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.Cycle.Interface.S3.Calls

/-!
# S3 V2 `callSub` Step-layer exception calls (`Call.exc e`, all 10 `Exc` constructors, D1029)

Ports v10 `S3ExcCalls*` with abstract receipt/invariant output so `Cycle/Proof/S3V2/CallSub.lean`
upgrades every `Call.exc e` to `RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)` with zero
`ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3CallSub
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]

private theorem haveEL_of_el2At' {r : Regs} (h : el2At r = true) : haveEL r EL2 = true := by
  unfold el2At hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, h.1, Bool.true_or]

private theorem el_of_receipt {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {mid tE : State} (hRec : Receipt entrySub el rec ret off mid tE) :
    tE.regs.PSTATE.EL = el := by
  obtain ⟨q, d, _, _, _, hPs, _⟩ := hRec
  rw [hPs]; dsimp only; unfold entryPState
  simp only [apply_ite (fun p : ProcState => p.EL), ite_self]

private theorem el2At_of_entryCtx {s entry : State} (hCER : CycleExecReady s)
    (hR : entry.regs = s.regs) (hCtx : Iesb.EntryCtx EL2 entry) : el2At s.regs = true := by
  have hAv := hCtx.haveEL
  unfold Exception.Query at hAv
  rw [Regime.haveEL_run, EStateM.Result.ok.injEq, hR] at hAv
  unfold haveEL at hAv
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true] at hAv
  have hNo32 : featureAt s.regs .FEAT_AA32EL2 = false := hCER.1.user.noAArch32Above.2.1
  rw [hNo32, Bool.or_false] at hAv
  unfold el2At hasEL2 nonSecure
  simp only [hAv, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
  by_cases h3 : hasEL3 s.regs = true
  · left; right; exact beq_iff_eq.2 hCER.2.2.2
  · left; left; exact Bool.eq_false_iff.2 h3

private theorem el2Enabled_eq_el2At' (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (el2Enabled s).1 = el2At s.regs := by
  have h1 := IsaWitness.Std.Mem.el2_run s.regs h32 h64 s rfl
  have h2 := el2Enabled_run s
  rw [h1] at h2
  exact (EStateM.Result.ok.inj h2).1.symm

private theorem el2Query_run (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EL2Enabled () s = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) := by
  rw [el2Enabled_run, el2EnabledSites s h32 h64]

private theorem same_of_bumps (sites : List Nat) (s : State) :
    Drive.Same s (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem take_to_receipt (hEd : EdscrPreserved12) {s mid : State}
    (hCER : CycleExecReady s) (hLive : EntryLivenessConfig s.regs)
    (hNoRme : featureAt s.regs .FEAT_RME = false) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false) (hA64 : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hSame : Drive.Same s mid) {el : BitVec 2}
    (hT : el = 1#2 ∨ (el = 2#2 ∧ el2At s.regs = true))
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hKind : EntryLivenessKindExt rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hFar : reportsFar rec.exceptype = false) :
    ∃ tE, AArch64_TakeException el rec ret off mid = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcReceipt s tE := by
  have hel12 : el = 1#2 ∨ el = 2#2 := hT.elim Or.inl (fun h => Or.inr h.1)
  have hCtx : Iesb.EntryCtx el mid :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hNoTme hSame.1 el hT
  have hQuiet : CatchQuiet mid := catchQuiet_of_off hCER.1.off hSame.1
  have hTaken : ∃ tE, AArch64_TakeException el rec ret off mid =
      .error (.User (.Error_ExceptionTaken ())) tE := by
    rcases hKind with hBase | hSS
    · exact takeException_el0_taken el rec ret off mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hLive)
        (EntryLivenessRecord.intro hBase (fun _ => hSame.1 ▸ hA64) hNoPa)
    · exact hSve.takeException_el0_taken_sveSme el rec ret off mid hCtx hQuiet
        (hSame.1 ▸ hCER.1.user.el0) (hSame.1 ▸ hLive) (hSame.1 ▸ hA64) hSS hNoPa
  obtain ⟨tE, hTk⟩ := hTaken
  have hObs := (takeException_observed el rec ret off mid hCtx hQuiet).2
    (.Error_ExceptionTaken ()) tE hTk
  have hEdF : tE.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd el rec ret off mid tE hel12 hCtx hQuiet (hSame.1 ▸ hNoBrbe) hTk
    rwa [hSame.1] at h1
  have hEl2 : el = EL2 → el2At s.regs = true := by
    intro h2
    rcases hT with h1 | ⟨_, he2⟩
    · rw [h2] at h1; cases h1
    · exact he2
  exact ⟨tE, hTk, el, rec, ret, off, mid, hel12, hSame.1, hSame.2.1, hSame.2.2.1,
    el_of_receipt hObs.2, hEl2, hObs.2, hFar, hEdF⟩

private theorem swBrk_handoff (imm : BitVec 16) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let tg := if el2At s.regs && (hcrTge s.regs ||
        ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1)) then EL2 else EL1
    Lead (AArch64_SoftwareBreakpoint imm) s (fun next => ∃ record,
      record.exceptype = .Exception_SoftwareBreakpoint ∧ record.pavalid = false ∧
      next = AArch64_TakeException tg record s.regs._PC 0) := by
  let before := BtiStep.bumpsState (el2Sites s.regs) s
  have hSame : Drive.Same s before := same_of_bumps _ s
  have hEl2 := el2Query_run s h32 h64
  obtain ⟨rec0, actual, hSyn, hRecSame, hKind, hNoPa⟩ :
      ∃ r t, ExceptionSyndrome .Exception_SoftwareBreakpoint before = .ok r t ∧
        Drive.Same before t ∧ r.exceptype = .Exception_SoftwareBreakpoint ∧ r.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  let rep := { rec0 with syndrome := Sail.BitVec.updateSubrange rec0.syndrome 15 0 imm }
  let tg := if el2At s.regs && (hcrTge s.regs ||
      ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1)) then EL2 else EL1
  refine ⟨AArch64_TakeException tg rep s.regs._PC 0, actual, ⟨rep, hKind, hNoPa, rfl⟩,
    ⟨hRecSame.1.trans hSame.1, hRecSame.2.1.trans hSame.2.1,
     hRecSame.2.2.1.trans hSame.2.2.1, hRecSame.2.2.2.trans hSame.2.2.2⟩, ?_⟩
  have hPc : ∀ t : State, ThisInstrAddr 64 t = .ok t.regs._PC t := thisInstrAddr_run
  have hBRegs : before.regs = s.regs := hSame.1
  have hARegs : actual.regs = s.regs := hRecSame.1.trans hSame.1
  have hLow : (BitVec.toNat EL0 >b BitVec.toNat EL1) = false := rfl
  have hZero : ((0#2 : BitVec 2) == EL0) = true := rfl
  have hTgeDef : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = hcrTge s.regs := rfl
  have hBDef : BtiStep.bumpsState (el2Sites s.regs) s = before := rfl
  cases he : el2At s.regs <;> cases ht : hcrTge s.regs <;>
    simp only [AArch64_SoftwareBreakpoint, Bind.bind, EStateM.bind, EStateM.pure,
      PreSail.readReg_apply, pstate_get, el0, hEl2, hBDef, hPc, hBRegs, hARegs, hSyn, pure,
        pure_bind,
      hZero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hLow, tg, rep, he, hTgeDef, ht,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
      show (↑(0#4).toNat : Int) = 0 from rfl] <;> (try rfl)
  · cases (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs) == 1#1) <;> rfl

private theorem spAlign_handoff (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let tg := if el2At s.regs && hcrTge s.regs then EL2 else EL1
    Lead (AArch64_SPAlignmentFault ()) s (fun next => ∃ record,
      record.exceptype = .Exception_SPAlignment ∧ record.pavalid = false ∧
      next = AArch64_TakeException tg record s.regs._PC 0) := by
  obtain ⟨rec0, s1, hSyn, hS1, hKind, hNoPa⟩ :
      ∃ r t, ExceptionSyndrome .Exception_SPAlignment s = .ok r t ∧
        Drive.Same s t ∧ r.exceptype = .Exception_SPAlignment ∧ r.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  let before := BtiStep.bumpsState (el2Sites s1.regs) s1
  have hSame : Drive.Same s before :=
    have hB := same_of_bumps (el2Sites s1.regs) s1
    ⟨hB.1.trans hS1.1, hB.2.1.trans hS1.2.1, hB.2.2.1.trans hS1.2.2.1, hB.2.2.2.trans hS1.2.2.2⟩
  have hEl2 := el2Query_run s1 (hS1.1 ▸ h32) (hS1.1 ▸ h64)
  let tg := if el2At s.regs && hcrTge s.regs then EL2 else EL1
  refine ⟨AArch64_TakeException tg rec0 s.regs._PC 0, before, ⟨rec0, hKind, hNoPa, rfl⟩, hSame, ?_⟩
  have hPc : ∀ t : State, ThisInstrAddr 64 t = .ok t.regs._PC t := thisInstrAddr_run
  have hS1R : s1.regs = s.regs := hS1.1
  have hBRegs : before.regs = s.regs := hSame.1
  have hLow : (BitVec.toNat EL0 >b BitVec.toNat EL1) = false := rfl
  have hTgeDef : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = hcrTge s.regs := rfl
  have hBDef : BtiStep.bumpsState (el2Sites s.regs) s1 = before := by simp [before, hS1R]
  cases he : el2At s.regs <;> cases ht : hcrTge s.regs <;>
    simp only [AArch64_SPAlignmentFault, Bind.bind, EStateM.bind, EStateM.pure,
      PreSail.readReg_apply, pstate_get, el0, hEl2, hPc, hS1R, hBDef, hBRegs, hSyn, pure,
      ↓reduceIte, Bool.false_eq_true, hLow, tg, he, hTgeDef, ht,
      Bool.false_and, Bool.true_and, show (↑(0#4).toNat : Int) = 0 from rfl] <;> rfl

private theorem fpTrap_handoff (target : BitVec 2) (s : State)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    Lead (AArch64_AdvSIMDFPAccessTrap target) s (fun next =>
      ∃ (record : ExceptionRecord) (el : BitVec 2),
        ((el = EL2 ∧ el2At s.regs = true ∧ record.exceptype = .Exception_Uncategorized) ∨
          (el = target ∧ record.exceptype = .Exception_AdvSIMDFPAccessTrap)) ∧
        record.pavalid = false ∧ next = AArch64_TakeException el record s.regs._PC 0) := by
  let a := bumpState 1709 s
  obtain ⟨seed, hAct⟩ : ∃ seed, undefined_ExceptionRecord (nextLabel 1709 s) () a = .ok seed a :=
    ⟨_, rfl⟩
  have hEl2 := el2Query_run a h32 h64
  have hPc : ThisInstrAddr 64 s = .ok s.regs._PC s := thisInstrAddr_run s
  have hTgeDef : ∀ u : State, (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 1#1) =
      hcrTge u.regs := fun _ => rfl
  by_cases hR : target = EL1 ∧ el2At s.regs = true ∧ hcrTge s.regs = true
  · obtain ⟨rfl, he, ht⟩ := hR
    let t := BtiStep.bumpsState (el2Sites s.regs) a
    have hSameT : Drive.Same s t := same_of_bumps (1709 :: el2Sites s.regs) s
    obtain ⟨r0, u, hSyn, hSu, hKind, hNoPa⟩ :
        ∃ r u, ExceptionSyndrome .Exception_Uncategorized t = .ok r u ∧
          Drive.Same t u ∧ r.exceptype = .Exception_Uncategorized ∧ r.pavalid = false :=
      ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨AArch64_TakeException EL2 r0 s.regs._PC 0, u,
      ⟨r0, EL2, .inl ⟨rfl, he, hKind⟩, hNoPa, rfl⟩,
      ⟨hSu.1.trans hSameT.1, hSu.2.1.trans hSameT.2.1,
       hSu.2.2.1.trans hSameT.2.2.1, hSu.2.2.2.trans hSameT.2.2.2⟩, ?_⟩
    simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, hPc, occLabel_run,
      show bumpState 1709 s = a from rfl, hAct, beq_self_eq_true, ↓reduceIte, hEl2,
      show a.regs = s.regs from rfl, he, hTgeDef, ht, PreSail.readReg_apply,
      BtiStep.bumpsState_regs, pure, EStateM.pure,
      show BtiStep.bumpsState (el2Sites s.regs) a = t from rfl, hSameT.1, hSyn,
      show (↑(0#4).toNat : Int) = 0 from rfl]
  · let t := if target = EL1 then BtiStep.bumpsState (el2Sites s.regs) a else a
    have hSameT : Drive.Same s t := by
      by_cases h1 : target = EL1
      · simp only [t, h1, ite_true]; exact same_of_bumps (1709 :: el2Sites s.regs) s
      · simp only [t, h1, ite_false]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨r0, u, hSyn, hSu, hKind, hNoPa⟩ :
        ∃ r u, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t = .ok r u ∧
          Drive.Same t u ∧ r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false :=
      ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    let c := bumpState 725 u
    let f := bumpState 726 c
    have hSameF : Drive.Same s f :=
      ⟨hSu.1.trans hSameT.1, hSu.2.1.trans hSameT.2.1,
       hSu.2.2.1.trans hSameT.2.2.1, hSu.2.2.2.trans hSameT.2.2.2⟩
    have h32f := usingAArch32_run f (hSameF.1 ▸ a64) (hSameF.1 ▸ h64)
    obtain ⟨cv, hcv⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 u) 4 c = .ok v c := ⟨_, rfl⟩
    obtain ⟨sv, hsv⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 c) 5 f = .ok v f := ⟨_, rfl⟩
    let val := Sail.BitVec.updateSubrange (BitVec.update sv 4 (Bit 1#1)) 3 0 0b1110#4
    have hCond : ConditionSyndrome () u = .ok val f := by
      simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, hcv, hsv, h32f,
        Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, val, c, f]
    let r1 := { r0 with syndrome := Sail.BitVec.updateSubrange r0.syndrome 24 20 val }
    have hStep : (do
        let r ← ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap
        let cond ← ConditionSyndrome ()
        AArch64_TakeException target
          { r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 cond }
          s.regs._PC (↑(0#4).toNat)) t = AArch64_TakeException target r1 s.regs._PC 0 f := by
      simp only [Bind.bind, EStateM.bind, hSyn, hCond, r1, show (↑(0#4).toNat : Int) = 0 from rfl]
    refine ⟨AArch64_TakeException target r1 s.regs._PC 0, f,
      ⟨r1, target, .inr ⟨rfl, hKind⟩, hNoPa, rfl⟩, hSameF, ?_⟩
    by_cases h1 : target = EL1
    · subst h1
      have hNot : el2At s.regs = false ∨ hcrTge s.regs = false := by
        cases he : el2At s.regs <;> cases ht : hcrTge s.regs
        · exact .inl rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd ⟨rfl, he, ht⟩ hR
      rcases hNot with he | ht
      · simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, hPc, occLabel_run,
          show bumpState 1709 s = a from rfl, hAct, beq_self_eq_true, ↓reduceIte, hEl2,
          show a.regs = s.regs from rfl, he, Bool.false_eq_true, pure, EStateM.pure]
        exact hStep
      · cases he : el2At s.regs
        · simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, hPc, occLabel_run,
            show bumpState 1709 s = a from rfl, hAct, beq_self_eq_true, ↓reduceIte, hEl2,
            show a.regs = s.regs from rfl, he, Bool.false_eq_true, pure, EStateM.pure]
          exact hStep
        · simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, hPc, occLabel_run,
            show bumpState 1709 s = a from rfl, hAct, beq_self_eq_true, ↓reduceIte, hEl2,
            show a.regs = s.regs from rfl, he, hTgeDef, ht, PreSail.readReg_apply,
            BtiStep.bumpsState_regs, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
          exact hStep
    · have hne : (target == EL1) = false := beq_eq_false_iff_ne.2 h1
      simp only [AArch64_AdvSIMDFPAccessTrap, Bind.bind, EStateM.bind, hPc, occLabel_run,
        show bumpState 1709 s = a from rfl, hAct, hne, Bool.false_eq_true, ↓reduceIte,
        pure, EStateM.pure]
      simp only [Bind.bind, EStateM.bind, t, h1, ite_false] at hStep; exact hStep

private theorem sysTrap0724_handoff (target : BitVec 2) (ec : Int) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (upper : target ≠ EL0) (avail : haveEL s.regs target = true)
    (a64 : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    Lead (AArch64_SystemAccessTrap target ec) s (fun next => ∃ record,
      (record.exceptype = .Exception_Uncategorized ∨
        record.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
        record.exceptype = .Exception_SystemRegisterTrap) ∧ record.pavalid = false ∧
      next = AArch64_TakeException target record s.regs._PC 0) := by
  have gate : (do
    if ((← do (pure ((← do (HaveEL target)) && ((target != EL0) : Bool)))) : Bool)
    then do
      let p ← readReg Register.PSTATE
      pure (BitVec.toNat target ≥b BitVec.toNat p.EL)
    else pure false : SailM Bool) s = .ok true s := by
    have level := Regime.haveEL_run target s
    rw [avail] at level
    have nonzero : (target != EL0) = true := by simpa using upper
    have lower : (BitVec.toNat target ≥b BitVec.toNat EL0) = true := by
      change decide (target.toNat ≥ 0) = true; simp
    simp only [bind, EStateM.bind, pure, EStateM.pure, level, nonzero,
      Bool.and_self, ↓reduceIte, PreSail.readReg_apply, pstate_get, el0, lower]
  unfold AArch64_SystemAccessTrap
  refine Exception.lead_bindv ⟨s, gate, rfl, rfl, rfl, rfl⟩ fun t same => ?_
  refine Exception.lr_keep same ⟨t, (rfl : ArmFull.assert true _ t = .ok () t), rfl, rfl, rfl, rfl⟩
    fun u stable => ?_
  refine Exception.lr_keep stable
    ⟨u, by rw [thisInstrAddr_run u, stable.1], rfl, rfl, rfl, rfl⟩ fun v afterPC => ?_
  refine Exception.lr_keep afterPC
    ⟨v, by simp [ThisInstr, PreSail.readReg_apply, afterPC.1]; rfl, rfl, rfl, rfl, rfl⟩
    fun w stable2 => ?_
  rcases hEc with rfl | rfl | rfl
  · obtain ⟨rec, u', hRun, hSw, hKind, hNoPa⟩ :
        ∃ r u', AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 0 w =
          .ok r u' ∧ Drive.Same w u' ∧ r.exceptype = .Exception_Uncategorized ∧
          r.pavalid = false := ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    refine Exception.lr_keep stable2 ⟨u', hRun, hSw.1, hSw.2.1, hSw.2.2.1, hSw.2.2.2⟩
      fun q _ => ⟨_, q, ⟨rec, .inl hKind, hNoPa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · let t0 := bumpState 2414 w
    let after := bumpState 6 (bumpState 137 (bumpState 721 t0))
    let c := bumpState 725 after
    let final := bumpState 726 c
    obtain ⟨_, hDraw⟩ : ∃ v, (do let l ← ArmFull.occLabel 2414; undefined_ExceptionRecord l () :
        SailM ExceptionRecord) w = .ok v t0 := ⟨_, rfl⟩
    obtain ⟨rep, hMade, hKind, hNoPa⟩ : ∃ r, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t0 =
        .ok r after ∧ r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false :=
      ⟨_, rfl, rfl, rfl⟩
    obtain ⟨cv, hcv⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 after) 4 c = .ok v c := ⟨_, rfl⟩
    obtain ⟨sv, hsv⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 c) 5 final = .ok v final
      := ⟨_, rfl⟩
    let val := Sail.BitVec.updateSubrange (BitVec.update sv 4 (Bit 1#1)) 3 0 0b1110#4
    let actual := { rep with syndrome := Sail.BitVec.updateSubrange rep.syndrome 24 20 val }
    have h32f := usingAArch32_run final (stable2.1 ▸ a64) (stable2.1 ▸ h64)
    have hCond : ConditionSyndrome () after = .ok val final := by
      simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, hcv, hsv, h32f,
        Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, val, c, final]
    have hRun : AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 7 w =
        .ok actual final := by
      unfold AArch64_SystemAccessTrapSyndrome
      simp only [Regime.bind_okS hDraw, Regime.bind_okS hMade, Regime.bind_okS hCond, actual]
      rfl
    refine Exception.lr_keep stable2 ⟨final, hRun, rfl, rfl, rfl, rfl⟩ fun q _ =>
      ⟨_, q, ⟨actual, .inr (.inl hKind), hNoPa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · let t0 := bumpState 2414 w
    let after := bumpState 6 (bumpState 137 (bumpState 721 t0))
    obtain ⟨_, hDraw⟩ : ∃ v, (do let l ← ArmFull.occLabel 2414; undefined_ExceptionRecord l () :
        SailM ExceptionRecord) w = .ok v t0 := ⟨_, rfl⟩
    obtain ⟨rep, hMade, hK, hP⟩ : ∃ r, ExceptionSyndrome .Exception_SystemRegisterTrap t0 =
        .ok r after ∧ r.exceptype = .Exception_SystemRegisterTrap ∧ r.pavalid = false :=
      ⟨_, rfl, rfl, rfl⟩
    have hTi : ThisInstr () after = .ok (Register.«__ThisInstr».get after.regs) after := rfl
    obtain ⟨rec, hRun, hKind, hNoPa⟩ :
        ∃ r, AArch64_SystemAccessTrapSyndrome (Register.«__ThisInstr».get s.regs) 24 w =
          .ok r after ∧ r.exceptype = .Exception_SystemRegisterTrap ∧ r.pavalid = false := by
      unfold AArch64_SystemAccessTrapSyndrome
      simp only [Regime.bind_okS hDraw, Regime.bind_okS hMade, Regime.bind_okS hTi, pure,
        EStateM.pure]
      exact ⟨_, rfl, hK, hP⟩
    refine Exception.lr_keep stable2 ⟨after, hRun, rfl, rfl, rfl, rfl⟩ fun q _ =>
      ⟨_, q, ⟨rec, .inr (.inr hKind), hNoPa, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Master Step-layer `Call.exc e` theorem covering all 10 `Exc` constructors. -/
theorem exc_step (hEd : EdscrPreserved12) {s : State}
    (hCER : CycleExecReady s) (hLive : EntryLivenessConfig s.regs)
    (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hNoRme : featureAt s.regs .FEAT_RME = false)
    (hNoNv2 : featureAt s.regs .FEAT_NV2 = false)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hA64 : s.regs.«__ThisInstrEnc» = .__A64)
    (e : Exc) (hNotAb : ∀ va acc, e ≠ .alignmentAbort va acc) (hP : ExcCallPremise s e) :
    (∃ t, (Call.exc e).run s = .ok () t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) ∨
    (∃ tE, (Call.exc e).run s = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcReceipt s tE) := by
  have hNeT16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [hA64]; intro h; cases h
  cases e with
  | undefinedFault =>
    obtain ⟨el, rec, entry, tE, hel12, htype, hSame, hCtx, hQuiet, hTaken, hUndef, hEL, hRec, -,
      -⟩ :=
      IsaWitness.ModelIface.Step.S3Undef.undef_take_pf s hCER hLive hNoTme
    have hEdF : tE.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR := by
      have h1 := hEd el rec s.regs._PC 0 entry tE hel12 hCtx hQuiet (hSame.1 ▸ hNoBrbe) hTaken
      rwa [hSame.1] at h1
    have hEl2 : el = EL2 → el2At s.regs = true := by
      intro h2; subst h2
      exact el2At_of_entryCtx hCER hSame.1 hCtx
    exact .inr ⟨tE, hUndef, el, rec, s.regs._PC, 0, entry, hel12, hSame.1, hSame.2.1, hSame.2.2.1,
      hEL, hEl2, hRec, (by rw [htype]; rfl), hEdF⟩
  | branchTargetException va =>
    obtain ⟨next, mid, ⟨rec, hKind, _, hNoPa, hNext⟩, hSame, hRun⟩ :=
      branchTargetException_handoff_with_record va s hCER.1.user.el0
        hCER.1.user.noAArch32Above.2.2
    have hE2 := el2Enabled_eq_el2At' s hCER.1.user.noAArch32Above hCER.1.user.aa64el0
    have hT : undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = 1#2 ∨
        (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = 2#2 ∧
          el2At s.regs = true) := by
      rw [hE2]; unfold undefTarget
      cases he : el2At s.regs <;> cases ht : (Register.HCR_EL2.get s.regs).getLsbD 27 <;>
        simp [EL1, EL2]
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      hSame hT (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa
      (by rw [hKind]; rfl)
    exact .inr ⟨tE, by
      rw [show (Call.exc (.branchTargetException va)).run s =
        AArch64_BranchTargetException va s from rfl, hRun, hNext, hTk], hR⟩
  | alignmentAbort va acc => exact (hNotAb va acc rfl).elim
  | takeException el rec ret off =>
    obtain ⟨hT, hKind, hNoPa, hFar, _⟩ := hP
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      ⟨rfl, rfl, rfl, rfl⟩ hT hKind hNoPa hFar
    exact .inr ⟨tE, hTk, hR⟩
  | callSupervisor imm =>
    have hA64i : IsaWitness.Std.UserView.StepInt.ThisInstrA64 s.regs :=
      (IsaWitness.Std.UserView.StepInt.thisInstrA64_iff).2 hA64
    obtain ⟨next, mid, ⟨rec, hKind, hNoPa, hNext⟩, hSame, hRun⟩ :=
      IsaWitness.Std.UserView.Decode.svc_handoff_with_record imm s hCER.1.user
        hA64i hCER.2 hCER.1.off.mdscr.1
    have hE2 := el2Enabled_eq_el2At' s hCER.1.user.noAArch32Above hCER.1.user.aa64el0
    have hT : undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = 1#2 ∨
        (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) = 2#2 ∧
          el2At s.regs = true) := by
      rw [hE2]; unfold undefTarget
      cases he : el2At s.regs <;> cases ht : (Register.HCR_EL2.get s.regs).getLsbD 27 <;>
        simp [EL1, EL2]
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      hSame hT (ret := s.regs._PC + 4) (off := 0)
      (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa (by rw [hKind]; rfl)
    exact .inr ⟨tE, by
      rw [show (Call.exc (.callSupervisor imm)).run s = AArch64_CallSupervisor imm s from rfl,
        hRun, hNext, hTk], hR⟩
  | checkSupervisorTrap imm =>
    obtain ⟨next, mid, hOut, hSame, hRun⟩ :=
      IsaWitness.Std.UserView.Decode.svcTrap_handoff imm s hCER.1.user
    rw [IsaWitness.Std.UserView.Decode.trapOutcome_iff] at hOut
    rcases hOut with rfl | ⟨hE2En, rec, hKind, hNoPa, rfl⟩
    · exact .inl ⟨mid, by
        rw [show (Call.exc (.checkSupervisorTrap imm)).run s =
          AArch64_CheckForSVCTrap imm s from rfl, hRun]; rfl, hSame.1, hSame.2.1, hSame.2.2.1⟩
    · have hE2 : el2At s.regs = true :=
        (el2Enabled_eq_el2At' s hCER.1.user.noAArch32Above hCER.1.user.aa64el0).symm.trans hE2En
      obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
        hSame (el := EL2) (.inr ⟨rfl, hE2⟩) (ret := s.regs._PC) (off := 0)
        (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa (by rw [hKind]; rfl)
      exact .inr ⟨tE, by
        rw [show (Call.exc (.checkSupervisorTrap imm)).run s =
          AArch64_CheckForSVCTrap imm s from rfl, hRun]
        show EStateM.bind (AArch64_TakeException EL2 rec s.regs._PC 0) _ mid = _
        unfold EStateM.bind; rw [hTk], hR⟩
  | softwareBreakpoint imm =>
    obtain ⟨next, mid, ⟨rec, hKind, hNoPa, hNext⟩, hSame, hRun⟩ :=
      swBrk_handoff imm s hCER.1.user.el0 hCER.1.user.noAArch32Above hCER.1.user.aa64el0
    have hT : (if el2At s.regs && (hcrTge s.regs ||
        ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1)) then EL2 else EL1) = 1#2 ∨
      ((if el2At s.regs && (hcrTge s.regs ||
        ((_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs)) == 1#1)) then EL2 else EL1) = 2#2 ∧
        el2At s.regs = true) := by
      cases he : el2At s.regs <;> cases ht : hcrTge s.regs <;>
        cases hd : (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs) == 1#1) <;>
        simp [EL1, EL2]
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      hSame hT (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa
      (by rw [hKind]; rfl)
    exact .inr ⟨tE, by
      rw [show (Call.exc (.softwareBreakpoint imm)).run s =
        AArch64_SoftwareBreakpoint imm s from rfl, hRun, hNext, hTk], hR⟩
  | spAlignmentFault =>
    obtain ⟨next, mid, ⟨rec, hKind, hNoPa, hNext⟩, hSame, hRun⟩ :=
      spAlign_handoff s hCER.1.user.el0 hCER.1.user.noAArch32Above hCER.1.user.aa64el0
    have hT : (if el2At s.regs && hcrTge s.regs then EL2 else EL1) = 1#2 ∨
        ((if el2At s.regs && hcrTge s.regs then EL2 else EL1) = 2#2 ∧ el2At s.regs = true) := by
      cases he : el2At s.regs <;> cases ht : hcrTge s.regs <;> simp [EL1, EL2]
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      hSame hT (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa
      (by rw [hKind]; rfl)
    exact .inr ⟨tE, by
      rw [show (Call.exc .spAlignmentFault).run s = AArch64_SPAlignmentFault () s from rfl,
        hRun, hNext, hTk], hR⟩
  | fpAccessTrap target =>
    obtain ⟨next, mid, ⟨rec, el, hCase, hNoPa, hNext⟩, hSame, hRun⟩ :=
      fpTrap_handoff target s hCER.1.user.noAArch32Above hCER.1.user.aa64el0 hCER.1.user.aarch64
    rcases hCase with ⟨rfl, he2, hKind⟩ | ⟨hEqEl, hKind⟩
    · obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
        hSame (el := EL2) (.inr ⟨rfl, he2⟩) (ret := s.regs._PC) (off := 0)
        (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa (by rw [hKind]; rfl)
      exact .inr ⟨tE, by
        rw [show (Call.exc (.fpAccessTrap target)).run s =
          AArch64_AdvSIMDFPAccessTrap target s from rfl, hRun, hNext, hTk], hR⟩
    · subst hEqEl
      obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
        hSame (el := el) hP (ret := s.regs._PC) (off := 0)
        (Or.inl (by rw [hKind, entryLivenessKind_iff]; simp)) hNoPa (by rw [hKind]; rfl)
      exact .inr ⟨tE, by
        rw [show (Call.exc (.fpAccessTrap el)).run s =
          AArch64_AdvSIMDFPAccessTrap el s from rfl, hRun, hNext, hTk], hR⟩
  | systemAccessTrap target ec =>
    obtain ⟨hEc, hT⟩ := hP
    have hne0 : target ≠ EL0 := by rcases hT with rfl | ⟨rfl, _⟩ <;> decide
    have hAvail : haveEL s.regs target = true := by
      rcases hT with rfl | ⟨rfl, he2⟩
      · rfl
      · exact haveEL_of_el2At' he2
    obtain ⟨next, mid, ⟨rec, hKind, hNoPa, hNext⟩, hSame, hRun⟩ :=
      sysTrap0724_handoff target ec s hCER.1.user.el0 hne0 hAvail hCER.1.user.aarch64
        hCER.1.user.aa64el0 hEc
    have hK : EntryLivenessKind rec.exceptype := by
      rcases hKind with h | h | h <;> rw [h, entryLivenessKind_iff] <;> simp
    have hF : reportsFar rec.exceptype = false := by
      rcases hKind with h | h | h <;> rw [h] <;> rfl
    obtain ⟨tE, hTk, hR⟩ := take_to_receipt hEd hCER hLive hNoRme hNoTme hNoBrbe hNeT16
      hSame hT (.inl hK) hNoPa (hF)
    exact .inr ⟨tE, by
      rw [show (Call.exc (.systemAccessTrap target ec)).run s =
        AArch64_SystemAccessTrap target ec s from rfl, hRun, hNext, hTk], hR⟩

end IsaWitness.ModelIface.Step.S3CallSub
