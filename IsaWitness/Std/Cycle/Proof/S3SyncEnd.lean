/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S5EndOfInstr

/-!
# S3 Synchronous Exception Epilogue (`SyncEnd`) & `_EDSCR` Preservation

Proves `syncEnd_of_epilogueReady`: from `CycleEpilogueReady tE`, `tE.regs.ShouldAdvanceIT = false`,
and `tE.regs.__ThisInstrEnc = .__A64 ∨ tE.regs.__BranchTaken = true` (both EL0 normal retirement
and EL1/EL2 synchronous exception entry states), `userEnd tE` succeeds with `.ok () t` satisfying
signed `SyncEnd tE t` (`userEnd tE = .ok () t`, `EndOfInstructionPost tE t`, `FAR_EL1`/`FAR_EL2`
preserved) AND `Register._EDSCR.get t.regs = Register._EDSCR.get tE.regs`.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- Shared `SyncEnd` + `_EDSCR` preservation theorem for all synchronous exception entry states
(`PartFetch`, `PartTaken`) and EL0 normal retirement states. -/
theorem syncEnd_of_epilogueReady
    (tE : State)
    (hEp : CycleEpilogueReady tE)
    (hNoIT : Register.ShouldAdvanceIT.get tE.regs = false)
    (hA64OrBranch : Register.__ThisInstrEnc.get tE.regs = .__A64 ∨ Register.__BranchTaken.get tE.regs = true) :
    ∃ t : State,
      SyncEnd tE t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get tE.regs := by
  obtain ⟨hIdle, hStep⟩ := (cycleEpilogueReady_iff tE).1 hEp
  have hspe := Debug.Off.spePost_idle_run tE hIdle
  generalize hE : ((Register.__ThisInstr.get tE.regs).extractLsb' 12 20 == 0b11010110100111110000#20) = isEret
  let r1 : Regs := Register.InGuardedPage.set false tE.regs
  let r2 : Regs := if !isEret then { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } else r1
  let r3 : Regs := Register.BTypeNext.set 0b00#2 r2
  let r4 : Regs := if !Register.__BranchTaken.get tE.regs then Register._PC.set (tE.regs._PC + 4#64) r3 else r3
  let s4 : State := { tE with regs := r4 }
  have hpost4 : EndOfInstructionPost tE s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · intro hne
      have hisF : isEret = false := hE ▸ beq_false_of_ne hne
      dsimp only [s4, r4, r3, r2, r1]; rw [hisF]; cases Register.__BranchTaken.get tE.regs <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hfar1_4 : s4.regs.bank_BitVec_64 .FAR_EL1 = tE.regs.bank_BitVec_64 .FAR_EL1 := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hfar2_4 : s4.regs.bank_BitVec_64 .FAR_EL2 = tE.regs.bank_BitVec_64 .FAR_EL2 := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hedscr_4 : Register._EDSCR.get s4.regs = Register._EDSCR.get tE.regs := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hbr3 : Register.__BranchTaken.get r3 = Register.__BranchTaken.get tE.regs := by
    dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hpc3 : r3._PC = tE.regs._PC := by
    dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hit4 : Register.ShouldAdvanceIT.get s4.regs = false := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> exact hNoIT
  have hss4 : Register.ShouldAdvanceSS.get s4.regs = Register.ShouldAdvanceSS.get tE.regs := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hend_eq :
      userEnd tE =
        (if Register.ShouldAdvanceSS.get tE.regs then SSAdvance () else pure ()) s4 := by
    have hthis1 : Register.__ThisInstr.get r1 = Register.__ThisInstr.get tE.regs := rfl
    change endOfInstruction tE = _
    unfold endOfInstruction
    rw [bind_okS hspe]
    rw [bind_okS (show writeReg Register.InGuardedPage false tE = .ok () { tE with regs := r1 } from rfl)]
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
            writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int len 8)) 63 0)
          let advIT ← readReg Register.ShouldAdvanceIT
          if advIT then AArch32_ITAdvance ()
          let advSS ← readReg Register.ShouldAdvanceSS
          if advSS then SSAdvance ()) { tE with regs := r2 } =
        (if Register.ShouldAdvanceSS.get tE.regs then SSAdvance () else pure ()) s4 := by
      rw [bind_okS (show writeReg Register.BTypeNext 0b00#2 { tE with regs := r2 } = .ok () { tE with regs := r3 } from rfl)]
      rw [bind_okS (show readReg Register.__BranchTaken { tE with regs := r3 } = .ok (Register.__BranchTaken.get tE.regs) { tE with regs := r3 } from by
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
        rw [bind_okS (show readReg Register.ShouldAdvanceSS s4 = .ok (Register.ShouldAdvanceSS.get tE.regs) s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceSS.get s4.regs) s4 = _; rw [hss4])]
      cases hbt : Register.__BranchTaken.get tE.regs
      · simp only [Bool.not_false, ite_true]
        have henc : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
          rcases hA64OrBranch with h | h
          · exact h
          · rw [hbt] at h; cases h
        have henc3 : Register.__ThisInstrEnc.get r3 = .__A64 := by
          dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> exact henc
        rw [bind_okS (show readReg Register._PC { tE with regs := r3 } = .ok tE.regs._PC { tE with regs := r3 } from by
          change EStateM.Result.ok r3._PC _ = _; rw [hpc3])]
        rw [bind_okS (thisInstrLength_a64 { tE with regs := r3 } henc3)]
        rw [add_four_extract]
        have hs4eq : { tE with regs := Register._PC.set (tE.regs._PC + 4#64) r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_false, ite_true]
        rw [bind_okS (show writeReg Register._PC (tE.regs._PC + 4#64) { tE with regs := r3 } = .ok () s4 from by
          rw [← hs4eq]; rfl)]
        exact htail2
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hs4eq : { tE with regs := r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hs4eq]
        exact htail2
    cases his : isEret
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_false, ite_true]
      have hr2eq : { tE with regs := { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } } = { tE with regs := r2 } := by
        simp only [r2, his0, Bool.not_false, ite_true]
      rw [bind_okS (show readReg Register.PSTATE { tE with regs := r1 } = .ok r1.PSTATE { tE with regs := r1 } from rfl)]
      rw [bind_okS (show readReg Register.BTypeNext { tE with regs := r1 } = .ok r1.BTypeNext { tE with regs := r1 } from rfl)]
      rw [bind_okS (show writeReg Register.PSTATE { r1.PSTATE with BTYPE := r1.BTypeNext } { tE with regs := r1 } = .ok () { tE with regs := r2 } from by
        rw [← hr2eq]; rfl)]
      exact htail
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr2eq : { tE with regs := r1 } = { tE with regs := r2 } := by
        simp only [r2, his0, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hr2eq]
      exact htail
  simp only [syncEnd_iff, hend_eq]
  cases hssv : Register.ShouldAdvanceSS.get tE.regs
  · exact ⟨s4, ⟨rfl, hpost4, hfar1_4, hfar2_4⟩, hedscr_4⟩
  · simp only [ite_true]
    obtain ⟨noRme, has3, ns, h32, h64, hel2, hmdscr⟩ := (cycleEndRouting_iff tE).1 (hStep hssv)
    have hfeat4 : ∀ f, featureAt s4.regs f = featureAt tE.regs f := fun f => by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hscr4 : Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get tE.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hmd4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get tE.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hel2_4 : el2At s4.regs = el2At tE.regs := by
      have hf : s4.regs.FeatureImpl = tE.regs.FeatureImpl := by
        dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get tE.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
      simp only [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, featureAt, hf, hscr4]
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
    refine ⟨t, ⟨ht,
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

/-- Non-vacuous satisfiability witness for `syncEnd_of_epilogueReady`. -/
theorem s3_syncEnd_sat :
    ∃ tE : State,
      CycleEpilogueReady tE ∧
      Register.ShouldAdvanceIT.get tE.regs = false ∧
      (Register.__ThisInstrEnc.get tE.regs = .__A64 ∨ Register.__BranchTaken.get tE.regs = true) := by
  refine ⟨witStateLdr, ?_, by unfold witStateLdr witRegsLdr; decide,
    Or.inl rfl⟩
  refine ⟨witStateLdr_userReadyCycle.cfg.debugOff.speIdle, fun hss => ?_⟩
  have hF : witStateLdr.regs.ShouldAdvanceSS = false := by unfold witStateLdr witRegsLdr; decide
  rw [hF] at hss; cases hss


end IsaWitness.Std.Cycle.Proof
end
