/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEndRoute
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section

/-!
# S5 Proof: End-of-Instruction Bookkeeping

Proves `s5_endOfInstruction_proved`: under `Cfg` (`SPESampleInFlight = false`, `MDSCR_EL1.SS = 0`),
AArch64 encoding (`__ThisInstrEnc = __A64`, `ShouldAdvanceIT = false`), and `CycleEndRoute` routing,
`endOfInstruction` succeeds with `.ok () t` satisfying `EndOfInstructionPost s t`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]

source_success_projection_frame ssAdvance_nonReg : SSAdvance ()
  using (fun s : State => (s.mem, s.tags, s.choiceState))

theorem add_four_extract (pc : BitVec 64) :
    Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int 32 8)) 63 0 = pc + 4#64 := by
  have hdiv : fdiv_int 32 8 = 4 := by decide
  rw [hdiv]
  change Sail.BitVec.extractLsb (pc + BitVec.ofInt 64 4) 63 0 = pc + 4#64
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb]

theorem thisInstrLength_a64 (s : State) (henc : Register.__ThisInstrEnc.get s.regs = .__A64) :
    ThisInstrLength () s = .ok 32 s := by
  unfold ThisInstrLength
  rw [bind_okS (show readReg Register.__ThisInstrEnc s = .ok .__A64 s from by
    change EStateM.Result.ok (Register.__ThisInstrEnc.get s.regs) s = _; rw [henc])]
  rfl

theorem executingERET_eval (s : State) :
    AArch64_ExecutingERETInstr () s =
      .ok ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 == 0b11010110100111110000#20) s := by
  unfold AArch64_ExecutingERETInstr ThisInstr
  rw [bind_okS
      (show readReg Register.__ThisInstr s = .ok (Register.__ThisInstr.get s.regs) s from rfl)]
  have heq : Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb (Register.__ThisInstr.get
      s.regs) 31 12) =
      (Register.__ThisInstr.get s.regs).extractLsb' 12 20 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.castWidth, Sail.BitVec.extractLsb]
  rw [heq]
  rfl

/-- **S5 (proved end-of-instruction bookkeeping).**
Composes `Debug.Off.spePost_idle_run`, `InGuardedPage ← false`, `PSTATE.BTYPE ← BTypeNext`
(when not ERET), `BTypeNext ← 0`, `_PC ← _PC + 4` (when `!__BranchTaken`), skipped
`AArch32_ITAdvance`,
and quiet `SSAdvance` via `UserView.CycleEndRoute.ssAdvance_off_at`. -/
theorem s5_endOfInstruction_proved
    (s : State)
    (hcfg : Cfg s)
    (hel0 : s.regs.PSTATE.EL = 0#2)
    (henc : Register.__ThisInstrEnc.get s.regs = .__A64)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hssStep : Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t : State, endOfInstruction s = .ok () t ∧ EndOfInstructionPost s t := by
  have hspe := Debug.Off.spePost_idle_run s hcfg.debugOff.speIdle
  have hmdscr : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1 :=
      hcfg.debugOff.mdscr.1
  generalize hE : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 == 0b11010110100111110000#20)
      = isEret
  let r1 : Regs := Register.InGuardedPage.set false s.regs
  let r2 : Regs := if !isEret then { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } }
      else r1
  let r3 : Regs := Register.BTypeNext.set 0b00#2 r2
  let r4 : Regs := if !Register.__BranchTaken.get s.regs then
      Register._PC.set (s.regs._PC + 4#64) r3 else r3
  let s4 : State := { s with regs := r4 }
  have hpost4 : EndOfInstructionPost s s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
    · intro hne
      have hisF : isEret = false := hE ▸ beq_false_of_ne hne
      dsimp only [s4, r4, r3, r2, r1]; rw [hisF]; cases Register.__BranchTaken.get s.regs <;>
          (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true])
          <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
  have hbr3 : Register.__BranchTaken.get r3 = Register.__BranchTaken.get s.regs := by
    dsimp only [r3, r2, r1]; cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
  have henc3 : Register.__ThisInstrEnc.get r3 = .__A64 := by
    dsimp only [r3, r2, r1]; cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        exact henc
  have hpc3 : r3._PC = s.regs._PC := by
    dsimp only [r3, r2, r1]; cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
  have hit4 : Register.ShouldAdvanceIT.get s4.regs = false := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        exact hnoIT
  have hss4 : Register.ShouldAdvanceSS.get s4.regs = Register.ShouldAdvanceSS.get s.regs := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
        (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;>
        rfl
  have hend_eq :
      endOfInstruction s =
        (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
    have hthis1 : Register.__ThisInstr.get r1 = Register.__ThisInstr.get s.regs := rfl
    unfold endOfInstruction
    rw [bind_okS hspe]
    rw [bind_okS
        (show writeReg Register.InGuardedPage false s = .ok () { s with regs := r1 } from rfl)]
    rw [bind_okS (executingERET_eval { s with regs := r1 })]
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
          if advSS then SSAdvance ()) { s with regs := r2 } =
        (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
      rw [bind_okS (show writeReg Register.BTypeNext 0b00#2 { s with regs := r2 } = .ok ()
                      { s with regs := r3 } from rfl)]
      rw [bind_okS (show readReg Register.__BranchTaken { s with regs := r3 } = .ok
                      (Register.__BranchTaken.get s.regs) { s with regs := r3 } from by
        change EStateM.Result.ok (Register.__BranchTaken.get r3) _ = _; rw [hbr3])]
      have htail2 :
          (do
            let advIT ← readReg Register.ShouldAdvanceIT
            if advIT then AArch32_ITAdvance ()
            let advSS ← readReg Register.ShouldAdvanceSS
            if advSS then SSAdvance ()) s4 =
          (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
        rw [bind_okS (show readReg Register.ShouldAdvanceIT s4 = .ok false s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceIT.get s4.regs) s4 = _; rw [hit4])]
        simp only [Bool.false_eq_true, ite_false]
        rw [bind_okS (show readReg Register.ShouldAdvanceSS s4 = .ok (Register.ShouldAdvanceSS.get
                        s.regs) s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceSS.get s4.regs) s4 = _; rw [hss4])]
      cases hbt : Register.__BranchTaken.get s.regs
      · simp only [Bool.not_false, ite_true]
        rw [bind_okS (show readReg Register._PC { s with regs := r3 } = .ok s.regs._PC
                        { s with regs := r3 } from by
          change EStateM.Result.ok r3._PC _ = _; rw [hpc3])]
        rw [bind_okS (thisInstrLength_a64 { s with regs := r3 } henc3)]
        rw [add_four_extract]
        have hs4eq : { s with regs := Register._PC.set (s.regs._PC + 4#64) r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_false, ite_true]
        rw [bind_okS (show writeReg Register._PC (s.regs._PC + 4#64) { s with regs := r3 } = .ok ()
                        s4 from by
          rw [← hs4eq]; rfl)]
        exact htail2
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hs4eq : { s with regs := r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hs4eq]
        exact htail2
    cases his : isEret
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_false, ite_true]
      have hr2eq : { s with regs := { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } }
          = { s with regs := r2 } := by
        simp only [r2, his0, Bool.not_false, ite_true]
      rw [bind_okS (show readReg Register.PSTATE { s with regs := r1 } = .ok r1.PSTATE
                      { s with regs := r1 } from rfl)]
      rw [bind_okS (show readReg Register.BTypeNext { s with regs := r1 } = .ok r1.BTypeNext
                      { s with regs := r1 } from rfl)]
      rw [bind_okS (show writeReg Register.PSTATE { r1.PSTATE with BTYPE := r1.BTypeNext }
                      { s with regs := r1 } = .ok () { s with regs := r2 } from by
        rw [← hr2eq]; rfl)]
      exact htail
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr2eq : { s with regs := r1 } = { s with regs := r2 } := by
        simp only [r2, his0, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hr2eq]
      exact htail
  rw [hend_eq]
  cases hssv : Register.ShouldAdvanceSS.get s.regs
  · exact ⟨s4, rfl, hpost4⟩
  · simp only [ite_true]
    obtain ⟨noRme, has3, ns, h32, h64⟩ := hssStep hssv
    have hfeat4 : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
          (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true])
          <;> rfl
    have hscr4 : Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get s.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
          (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true])
          <;> rfl
    have hmd4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get s.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;>
          (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true])
          <;> rfl
    have hrunSS := UserView.CycleEndRoute.ssAdvance_off_at s4
      (by rw [hfeat4]; exact noRme)
      (by unfold haveEL at has3 ⊢; simpa [hfeat4] using has3)
      (by rw [hscr4]; exact ns)
      (by unfold noAArch32Above at h32 ⊢; simpa [hfeat4] using h32)
      (by rw [hfeat4]; exact h64)
      (fun h => by exfalso; rw [hpost4.elPreserved, hel0] at h; contradiction)
      (by rw [hmd4]; exact hmdscr)
    obtain ⟨⟨⟩, t, ht, hregs⟩ := hrunSS
    have hnr := ssAdvance_nonReg s4 () t ht
    have hmem : t.mem = s4.mem := congrArg (·.1) hnr
    have htags : t.tags = s4.tags := congrArg (·.2.1) hnr
    have hch : t.choiceState = s4.choiceState := congrArg (·.2.2) hnr
    exact ⟨t, ht,
      ⟨by rw [hregs]; exact hpost4.pcAdvance,
       fun hne => by rw [hregs]; exact hpost4.btypeUpdate hne,
       by rw [hregs]; exact hpost4.btypeNextZero,
       by rw [hregs]; exact hpost4.notGuarded,
       by rw [hregs]; exact hpost4.elPreserved,
       hmem.trans hpost4.memPreserved,
       htags.trans hpost4.tagsPreserved,
       hch.trans hpost4.choicePreserved⟩⟩

/-- **S5 (signed name; S5 amended by Doug 2026-12-09).**
Exact signed S5 signature with the NonSecure software-step scope (`hssStep`) stated explicitly. -/
theorem s5_endOfInstruction
    (s : State)
    (hcfg : Cfg s)
    (hel0 : s.regs.PSTATE.EL = 0#2)
    (_ha64 : s.regs.PSTATE.nRW = 0#1)
    (henc : Register.__ThisInstrEnc.get s.regs = .__A64)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hssStep : Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t : State, endOfInstruction s = .ok () t ∧ EndOfInstructionPost s t :=
  s5_endOfInstruction_proved s hcfg hel0 henc hnoIT hssStep


/-- NEW (SPRINT-90): the signed Cycle [F] statement, from the verbatim port above. -/
theorem s5_endOfInstruction_holds : s5_endOfInstruction_stmt :=
  fun s hcfg hel0 ha64 henc hnoIT hssStep => s5_endOfInstruction s hcfg hel0 ha64 henc hnoIT hssStep

end IsaWitness.Std.Cycle.Proof
