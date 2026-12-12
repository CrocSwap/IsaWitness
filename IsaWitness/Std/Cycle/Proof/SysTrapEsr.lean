/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SysTrapHandoffK
public import IsaWitness.Std.Cycle.Proof.SvcCallEsr
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D391 SysTrapEsr: the syndrome written by the EL0 system access trap

For the system access trap (classes 0, 7 and 24; target EL1, or EL2 when enabled) reached from EL0
(`sysTrapPC_esr`): the taken state is at the target level, its `entryEsr` is `ESR_el`, the exception class (bits
26..31) is the class argument (0x00, 0x07 or 0x18), and for class 0x18 (trapped MSR/MRS) the ISS carries the live
instruction word's fields: Op0 = w[20:19] at 21:20, Op2 = w[7:5] at 19:17, Op1 = w[18:16] at 16:14,
CRn = w[15:12] at 13:10, Rt = w[4:0] at 9:5, CRm = w[11:8] at 4:1, direction = w[21] at 0. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The class field of the written ESR value. -/
theorem esrValue_extract_class (q : EntryQ) (rec : ExceptionRecord) :
    (esrValue q rec).extractLsb' 26 6 = BitVec.ofInt 6 q.ec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold esrValue
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, decide_true,
    Bool.true_and]
  have h1 : ¬ (26 + j < 25) := by omega
  have h2 : ¬ (26 + j - 25 < 1) := by omega
  have h4 : 26 + j - 25 - 1 = j := by omega
  have h5 : 26 + j < 64 := by omega
  simp only [h1, h2, h4, ↓reduceIte]
  simp [h5] <;> intro h <;> omega

/-- The ISS field of the written ESR value is the record's syndrome. -/
theorem esrValue_extract_iss (q : EntryQ) (rec : ExceptionRecord) :
    (esrValue q rec).extractLsb' 0 25 = rec.syndrome := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold esrValue
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, decide_true,
    Bool.true_and, Nat.zero_add]
  have h5 : j < 64 := by omega
  simp [h5, hj]

theorem extractLsb'_of_low {x : BitVec 64} {y : BitVec 25} (h : x.extractLsb' 0 25 = y) (a b : Nat)
    (hab : a + b ≤ 25) : x.extractLsb' a b = y.extractLsb' a b := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : a + j < 25 := by omega
  simp [BitVec.getLsbD_extractLsb', hj, h1]

private theorem entryPState_EL'' (q : EntryQ) (el : BitVec 2) (p : ProcState) : (entryPState q el p).EL = el := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;> rfl

private theorem receipt_ec (s before t : State) (el : BitVec 2) (rec : ExceptionRecord) (n : Nat)
    (hExec : CycleExecReady s) (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) (same : Drive.Same s before)
    (hLevels : el = 1#2 ∨ el = 2#2) (hlow : ecLower rec.exceptype = some n) (hrep : reports rec = true)
    (hnv : (rec.exceptype == .Exception_NV2DataAbort) = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 before t) :
    t.regs.PSTATE.EL = el ∧ Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) ∧
      ∃ q : EntryQ, Release.Boundary.entryEsr t = esrValue q rec ∧ q.ec = ((n : Nat) : Int) := by
  obtain ⟨q, d, hq, -, -, hps, -, hesr, -⟩ := hRec
  have hEL : t.regs.PSTATE.EL = el := by
    rw [hps]
    exact entryPState_EL'' q el before.regs.PSTATE
  have hentry : Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Release.Boundary.entryEsr
    rcases hLevels with rfl | rfl <;> simp [hEL, esrOf]
  have hbr : before.regs = s.regs := same.1
  have user : Debug.UserCtx s := ((cycleExecReady_iff s).1 hExec).1.user
  have hlt : before.regs.PSTATE.EL.toNat < el.toNat := by
    rw [hbr, user.el0]; rcases hLevels with rfl | rfl <;> decide
  have hU : Query (UsingAArch32 ()) before false :=
    usingAArch32_false before (by rw [hbr]; exact user.aarch64) (by rw [hbr]; simp [user.aa64el0])
  have hT : before.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hbr]; exact hEnc
  have hcl := exceptionClassLowerV2 rec.exceptype n el before hlow hlt hU hT
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1 hrep
  have hx : entryExc el rec q.nv2 = rec := by
    simp [entryExc, hnv]
  rw [hx] at hq11
  obtain ⟨t1, e1, -⟩ := hq11
  obtain ⟨t2, e2, -⟩ := hcl
  rw [e1] at e2
  have hec : q.ec = ((n : Nat) : Int) := by
    injection e2 with h1
    exact congrArg Prod.fst h1
  exact ⟨hEL, hentry, q, hentry.trans (hesr hrep), hec⟩

/-- **SysTrapEsr.** -/
theorem sysTrapPC_esr {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ t, AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧ Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) ∧
      (Release.Boundary.entryEsr t).extractLsb' 26 6 = BitVec.ofInt 6 ec ∧
      (ec = 24 →
        (let e := Release.Boundary.entryEsr t
         let w := Register.«__ThisInstr».get s.regs
         e.extractLsb' 20 2 = w.extractLsb' 19 2 ∧ e.extractLsb' 17 3 = w.extractLsb' 5 3 ∧
         e.extractLsb' 14 3 = w.extractLsb' 16 3 ∧ e.extractLsb' 10 4 = w.extractLsb' 12 4 ∧
         e.extractLsb' 5 5 = w.extractLsb' 0 5 ∧ e.extractLsb' 1 4 = w.extractLsb' 8 4 ∧
         e.extractLsb' 0 1 = w.extractLsb' 21 1)) := by
  have hExec : CycleExecReady s := hE.1
  have hSync : CycleSynchronousEntryConfig s.regs := hE.2.1.1
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 (execW_iff.1 hE).2.1.2]; intro h; cases h
  have hUpper : el ≠ EL0 := by rcases hT with rfl | ⟨rfl, _⟩ <;> decide
  have hAvail : haveEL s.regs el = true := by
    rcases hT with rfl | ⟨rfl, hOn⟩
    · rfl
    · exact el2Enabled_haveEL s hOn
  obtain ⟨_, before, ⟨rec, hNoPa, rfl, k0, k7, k24⟩, same, hRouted⟩ :=
    systemTrapClasses_handoffK el ec s hExec.1.user.el0 hUpper hAvail
      hExec.1.user.aarch64 hExec.1.user.aa64el0 hEc
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hT with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hT with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  have hKindDisj : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
      rec.exceptype = .Exception_SystemRegisterTrap := by
    rcases hEc with h | h | h
    · exact Or.inl (k0 h)
    · exact Or.inr (Or.inl (k7 h))
    · exact Or.inr (Or.inr (k24 h).1)
  have hKindL : EntryLivenessKind rec.exceptype := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp))
  have hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; rfl)
  have hrep : reports rec = true := by
    rcases hKindDisj with hk | hk | hk <;> (simp only [reports, hk]; decide)
  have hnv : (rec.exceptype == .Exception_NV2DataAbort) = false := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; decide)
  obtain ⟨t, hTaken, -, hRec, -⟩ :=
    taken_of_handoff s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKindL hNoPa hNoFar
  have hrun := hRouted.trans hTaken
  have hlow : ecLower rec.exceptype = some ec.toNat := by
    rcases hEc with rfl | rfl | rfl
    · rw [k0 rfl]; rfl
    · rw [k7 rfl]; rfl
    · rw [(k24 rfl).1]; rfl
  obtain ⟨hEL, hentry, q, hq, hec⟩ :=
    receipt_ec s before t el rec ec.toNat hExec hEnc same hLevels hlow hrep hnv hRec
  have hecq : q.ec = ec := by
    rw [hec]; rcases hEc with rfl | rfl | rfl <;> rfl
  refine ⟨t, hrun, hEL, hentry, ?_, ?_⟩
  · rw [hq, esrValue_extract_class, hecq]
  · intro h24
    have iss := (k24 h24).2
    have low : (Release.Boundary.entryEsr t).extractLsb' 0 25 = rec.syndrome := by
      rw [hq, esrValue_extract_iss]
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := iss
    exact ⟨(extractLsb'_of_low low 20 2 (by omega)).trans i1, (extractLsb'_of_low low 17 3 (by omega)).trans i2,
      (extractLsb'_of_low low 14 3 (by omega)).trans i3, (extractLsb'_of_low low 10 4 (by omega)).trans i4,
      (extractLsb'_of_low low 5 5 (by omega)).trans i5, (extractLsb'_of_low low 1 4 (by omega)).trans i6,
      (extractLsb'_of_low low 0 1 (by omega)).trans i7⟩

end
end IsaWitness.Std.Cycle.Proof
