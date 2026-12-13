/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Cycle.Internal.S5EndOfInstr
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEndRoute

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]

private theorem exec_to_end' {s : State} (entry : CycleExecReady s) : CycleEpilogueReady s := by
  have h := entry.1
  have cfg := entry.2
  refine ⟨h.off.speIdle, fun _ => ?_⟩
  refine ⟨cfg.1, cfg.2.1, cfg.2.2, h.user.noAArch32Above, h.user.aa64el0, ?_, h.off.mdscr.1⟩
  rw [h.user.el0]
  exact fun disabled => False.elim (el2_ne disabled.symm)

/-- D903: shared `SyncEnd` + `_EDSCR` preservation for epilogue-ready states (v10 `S3SyncEnd`). -/
theorem syncEnd_of_epilogueReady
    (tE : State) (hEp : CycleEpilogueReady tE)
    (hNoIT : Register.ShouldAdvanceIT.get tE.regs = false)
    (hA64OrBranch : Register.__ThisInstrEnc.get tE.regs = .__A64 ∨
      Register.__BranchTaken.get tE.regs = true) :
    ∃ t : State,
      SyncEnd tE t ∧ Register._EDSCR.get t.regs = Register._EDSCR.get tE.regs := by
  obtain ⟨hIdle, hStep⟩ := hEp
  have hspe := Debug.Off.spePost_idle_run tE hIdle
  generalize hE :
    ((Register.__ThisInstr.get tE.regs).extractLsb' 12 20 == 0b11010110100111110000#20) = isEret
  let r1 : Regs := Register.InGuardedPage.set false tE.regs
  let r2 : Regs := if !isEret then
      { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } else r1
  let r3 : Regs := Register.BTypeNext.set 0b00#2 r2
  let r4 : Regs := if !Register.__BranchTaken.get tE.regs then
      Register._PC.set (tE.regs._PC + 4#64) r3 else r3
  let s4 : State := { tE with regs := r4 }
  -- Single-step projections avoid 4-deep Regs struct reduction.
  have hr2_pc : r2._PC = r1._PC := by dsimp only [r2]; cases isEret <;> rfl
  have hr2_bt : Register.__BranchTaken.get r2 = Register.__BranchTaken.get r1 := by
    dsimp only [r2]; cases isEret <;> rfl
  have hr2_enc : Register.__ThisInstrEnc.get r2 = Register.__ThisInstrEnc.get r1 := by
    dsimp only [r2]; cases isEret <;> rfl
  have hr2_it : Register.ShouldAdvanceIT.get r2 = Register.ShouldAdvanceIT.get r1 := by
    dsimp only [r2]; cases isEret <;> rfl
  have hr2_ss : Register.ShouldAdvanceSS.get r2 = Register.ShouldAdvanceSS.get r1 := by
    dsimp only [r2]; cases isEret <;> rfl
  have hr2_igp : Register.InGuardedPage.get r2 = Register.InGuardedPage.get r1 := by
    dsimp only [r2]; cases isEret <;> rfl
  have hr2_el : r2.PSTATE.EL = r1.PSTATE.EL := by dsimp only [r2]; cases isEret <;> rfl
  have hr2_b64 : r2.bank_BitVec_64 = r1.bank_BitVec_64 := by dsimp only [r2]; cases isEret <;> rfl
  have hr2_b32 : r2.bank_BitVec_32 = r1.bank_BitVec_32 := by dsimp only [r2]; cases isEret <;> rfl
  have hr2_feat : r2.FeatureImpl = r1.FeatureImpl := by dsimp only [r2]; cases isEret <;> rfl
  have hr2_btype : isEret = false → r2.PSTATE.BTYPE = r1.BTypeNext := by
    intro h; simp only [r2, h, Bool.not_false, ite_true]
  have hr4_pc :
      r4._PC = if !Register.__BranchTaken.get tE.regs then tE.regs._PC + 4#64 else r3._PC := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_pstate : r4.PSTATE = r3.PSTATE := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_btypeNext : r4.BTypeNext = r3.BTypeNext := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_igp : Register.InGuardedPage.get r4 = Register.InGuardedPage.get r3 := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_it : Register.ShouldAdvanceIT.get r4 = Register.ShouldAdvanceIT.get r3 := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_ss : Register.ShouldAdvanceSS.get r4 = Register.ShouldAdvanceSS.get r3 := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_b64 : r4.bank_BitVec_64 = r3.bank_BitVec_64 := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_b32 : r4.bank_BitVec_32 = r3.bank_BitVec_32 := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hr4_feat : r4.FeatureImpl = r3.FeatureImpl := by
    dsimp only [r4]; cases Register.__BranchTaken.get tE.regs <;> rfl
  have hbr3 : Register.__BranchTaken.get r3 = Register.__BranchTaken.get tE.regs := hr2_bt
  have hpc3 : r3._PC = tE.regs._PC := hr2_pc
  have hb64_4 : s4.regs.bank_BitVec_64 = tE.regs.bank_BitVec_64 := hr4_b64.trans hr2_b64
  have hb32_4 : s4.regs.bank_BitVec_32 = tE.regs.bank_BitVec_32 := hr4_b32.trans hr2_b32
  have hfeat_4 : s4.regs.FeatureImpl = tE.regs.FeatureImpl := hr4_feat.trans hr2_feat
  have hpost4 : EndOfInstructionPost tE s4 := by
    refine ⟨?_, ?_, hr4_btypeNext, hr4_igp.trans hr2_igp, ?_, rfl, rfl, rfl⟩
    · show r4._PC = _; rw [hr4_pc, hpc3]; cases Register.__BranchTaken.get tE.regs <;> rfl
    · intro hne
      have hisF : isEret = false := hE ▸ beq_false_of_ne hne
      show r4.PSTATE.BTYPE = _; rw [hr4_pstate]; exact hr2_btype hisF
    · show r4.PSTATE.EL = _; rw [hr4_pstate]; exact hr2_el
  have hfar1_4 : s4.regs.bank_BitVec_64 .FAR_EL1 = tE.regs.bank_BitVec_64 .FAR_EL1 :=
    congrFun hb64_4 .FAR_EL1
  have hfar2_4 : s4.regs.bank_BitVec_64 .FAR_EL2 = tE.regs.bank_BitVec_64 .FAR_EL2 :=
    congrFun hb64_4 .FAR_EL2
  have hedscr_4 : Register._EDSCR.get s4.regs = Register._EDSCR.get tE.regs :=
    congrFun hb32_4 ._EDSCR
  have hit4 : Register.ShouldAdvanceIT.get s4.regs = false :=
    (hr4_it.trans hr2_it).trans hNoIT
  have hss4 : Register.ShouldAdvanceSS.get s4.regs = Register.ShouldAdvanceSS.get tE.regs :=
    hr4_ss.trans hr2_ss
  have hend_eq :
      userEnd tE =
        (if Register.ShouldAdvanceSS.get tE.regs then SSAdvance () else pure ()) s4 := by
    have hthis1 : Register.__ThisInstr.get r1 = Register.__ThisInstr.get tE.regs := rfl
    change endOfInstruction tE = _
    unfold endOfInstruction
    rw [bind_okS hspe]
    rw [bind_okS (show writeReg Register.InGuardedPage false tE =
      .ok () { tE with regs := r1 } from rfl)]
    rw [bind_okS (executingERET_eval { tE with regs := r1 })]
    dsimp only
    rw [hthis1]
    have htail :
        (do
          writeReg Register.BTypeNext 0b00#2
          let btaken ← readReg Register.__BranchTaken
          if !btaken then do
            let pc ← readReg Register._PC
            let len ← ThisInstrLength ()
            writeReg Register._PC
              (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int len 8)) 63 0)
          let advIT ← readReg Register.ShouldAdvanceIT
          if advIT then AArch32_ITAdvance ()
          let advSS ← readReg Register.ShouldAdvanceSS
          if advSS then SSAdvance ()) { tE with regs := r2 } =
        (if Register.ShouldAdvanceSS.get tE.regs then SSAdvance () else pure ()) s4 := by
      rw [bind_okS (show writeReg Register.BTypeNext 0b00#2 { tE with regs := r2 } =
        .ok () { tE with regs := r3 } from rfl)]
      rw [bind_okS (show readReg Register.__BranchTaken { tE with regs := r3 } =
        .ok (Register.__BranchTaken.get tE.regs) { tE with regs := r3 } from by
          change EStateM.Result.ok (Register.__BranchTaken.get r3) _ = _; rw [hbr3])]
      have htail2 :
          (do
            let advIT ← readReg Register.ShouldAdvanceIT
            if advIT then AArch32_ITAdvance ()
            let advSS ← readReg Register.ShouldAdvanceSS
            if advSS then SSAdvance ()) s4 =
          (if Register.ShouldAdvanceSS.get tE.regs then SSAdvance () else pure ()) s4 := by
        rw [bind_okS (show readReg Register.ShouldAdvanceIT s4 = .ok false s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceIT.get s4.regs) s4 = _; rw [hit4])]
        simp only [Bool.false_eq_true, ite_false]
        rw [bind_okS (show readReg Register.ShouldAdvanceSS s4 =
          .ok (Register.ShouldAdvanceSS.get tE.regs) s4 from by
            change EStateM.Result.ok (Register.ShouldAdvanceSS.get s4.regs) s4 = _; rw [hss4])]
      cases hbt : Register.__BranchTaken.get tE.regs
      · simp only [Bool.not_false, ite_true]
        have henc : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
          rcases hA64OrBranch with h | h
          · exact h
          · rw [hbt] at h; cases h
        have henc3 : Register.__ThisInstrEnc.get r3 = .__A64 := hr2_enc.trans henc
        rw [bind_okS (show readReg Register._PC { tE with regs := r3 } =
          .ok tE.regs._PC { tE with regs := r3 } from by
            change EStateM.Result.ok r3._PC _ = _; rw [hpc3])]
        rw [bind_okS (thisInstrLength_a64 { tE with regs := r3 } henc3)]
        rw [add_four_extract]
        have hs4eq : { tE with regs := Register._PC.set (tE.regs._PC + 4#64) r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_false, ite_true]
        rw [bind_okS (show writeReg Register._PC (tE.regs._PC + 4#64) { tE with regs := r3 } =
          .ok () s4 from by rw [← hs4eq]; rfl)]
        exact htail2
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hs4eq : { tE with regs := r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hs4eq]
        exact htail2
    cases his : isEret
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_false, ite_true]
      have hr2eq :
          { tE with regs := { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } } =
          { tE with regs := r2 } := by
        simp only [r2, his0, Bool.not_false, ite_true]
      rw [bind_okS (show readReg Register.PSTATE { tE with regs := r1 } =
        .ok r1.PSTATE { tE with regs := r1 } from rfl)]
      rw [bind_okS (show readReg Register.BTypeNext { tE with regs := r1 } =
        .ok r1.BTypeNext { tE with regs := r1 } from rfl)]
      rw [bind_okS (show writeReg Register.PSTATE { r1.PSTATE with BTYPE := r1.BTypeNext }
        { tE with regs := r1 } = .ok () { tE with regs := r2 } from by rw [← hr2eq]; rfl)]
      exact htail
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr2eq : { tE with regs := r1 } = { tE with regs := r2 } := by
        simp only [r2, his0, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hr2eq]
      exact htail
  cases hssv : Register.ShouldAdvanceSS.get tE.regs
  · exact ⟨s4, ⟨by rw [hend_eq, hssv]; rfl, hpost4, hfar1_4, hfar2_4⟩, hedscr_4⟩
  · have hssEq : userEnd tE = SSAdvance () s4 := by rw [hend_eq, hssv]; rfl
    obtain ⟨noRme, has3, ns, h32, h64, hel2, hmdscr⟩ := hStep hssv
    have hfeat4 : ∀ f, featureAt s4.regs f = featureAt tE.regs f := fun f => by
      unfold featureAt; rw [hfeat_4]
    have hscr4 : Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get tE.regs :=
      congrFun hb64_4 .SCR_EL3
    have hmd4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get tE.regs :=
      congrFun hb64_4 .MDSCR_EL1
    have hel2_4 : el2At s4.regs = el2At tE.regs := by
      simp only [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, featureAt,
        hfeat_4, hscr4]
    have hrunSS := UserView.CycleEndRoute.ssAdvance_off_at s4
      (by rw [hfeat4]; exact noRme)
      (by unfold haveEL at has3 ⊢; simpa [hfeat4] using has3)
      (by rw [hscr4]; exact ns)
      (by unfold noAArch32Above at h32 ⊢; simpa [hfeat4] using h32)
      (by rw [hfeat4]; exact h64)
      (fun h => by rw [hel2_4]; exact hel2 (hpost4.elPreserved.symm.trans h))
      (by rw [hmd4]; exact hmdscr)
    obtain ⟨⟨⟩, t, ht, hregs⟩ := hrunSS
    have hnr := ssAdvance_nonReg s4 () t ht
    have hmem : t.mem = s4.mem := congrArg (·.1) hnr
    have htags : t.tags = s4.tags := congrArg (·.2.1) hnr
    have hch : t.choiceState = s4.choiceState := congrArg (·.2.2) hnr
    refine ⟨t, ⟨by rw [hssEq]; exact ht,
      ⟨by rw [hregs]; exact hpost4.pcAdvance,
       fun hne => by rw [hregs]; exact hpost4.btypeUpdate hne,
       by rw [hregs]; exact hpost4.btypeNextZero,
       by rw [hregs]; exact hpost4.notGuarded,
       by rw [hregs]; exact hpost4.elPreserved,
       hmem.trans hpost4.memPreserved,
       htags.trans hpost4.tagsPreserved,
       hch.trans hpost4.choicePreserved⟩,
      by rw [hregs]; exact hfar1_4,
      by rw [hregs]; exact hfar2_4⟩,
      by rw [hregs]; exact hedscr_4⟩

/-- D903: closes `S3V2Top.Leaves.earlyEndDone_of_execW` (v10 `S3EarlyEnd`). -/
theorem earlyEndDone_of_execW : S3V2F.earlyEndDone_of_execW := by
  intro sX u h
  obtain ⟨hCER, hFrame, hKmc, hIT, _, _⟩ := h
  have hel0 : u.regs.PSTATE.EL = 0#2 := hCER.1.user.el0
  have hEp : CycleEpilogueReady u := exec_to_end' hCER
  have hA64 : Register.__ThisInstrEnc.get u.regs = .__A64 := hFrame.2
  obtain ⟨t, hSyncEnd, hEdEq⟩ := syncEnd_of_epilogueReady u hEp hIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases hKmc.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdT : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdEq]
    exact hEdU
  have hFinalEL : t.regs.PSTATE.EL = 0#2 := hSyncEnd.2.1.elPreserved.trans hel0
  exact ⟨hel0, t, hSyncEnd.1, hSyncEnd.2.1, hFinalEL, hEdT⟩

end IsaWitness.Std.Cycle.Proof.S3V2Surge
