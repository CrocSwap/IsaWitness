/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress

/-!
# S3 (a2): the prefix to the fetch

`PartPrefix` under `BttNotReset` (proposed amendment A to `S3Hyp`): without it, the RESET branch of the
RESET check can run `CheckResetCatch` into `Halt DebugHalt_ResetCatch` (FEAT_DoPD, `CTIDEVCTL.RCE = 1`, DBGEN high),
which throws `Error_ExceptionTaken`, so the statement as drafted is open in that corner (reported to boss).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem resetCheck_notReset (s : State) (h : BttNotReset s.regs) : resetCheck s = .ok () s := by
  unfold BttNotReset at h
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases hx : s.regs.Branchtypetaken <;> first | exact absurd hx h | rfl
  simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]

public section

/-- **S3 (a2), `PartPrefix` under `BttNotReset`.** -/
theorem partPrefix_of_btt (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc) (hbtt : BttNotReset s.regs) (req : InterruptReq) (s0 s1 : State)
    (hdraws : cycleDraws s = .ok req s0) (hpend : TakePendingInterrupts req s0 = .ok false s1) :
    ∃ s2 drawn s3 s4, resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧
      userFetchAddr s3 = .ok s.regs._PC s4 := by
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady h.ready hbtt
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  obtain ⟨drawn, s3, hPref⟩ := userPrefix_ok s1 hStep1.off hStep1.cycle.edesrZero
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddr := userFetchAddr_run s3 (by rw [hs3]; exact hStep1.user.aarch64)
  have hpcW : (W CyclePrefix.pipeRegister () s1).regs._PC = s1.regs._PC := rfl
  have hpc : s3.regs._PC = s0.regs._PC := by rw [hs3, hpcW, hSame1.1]
  exact ⟨s1, drawn, s3, _, resetCheck_notReset s1 hStep1.btt, hPref, hpc ▸ hAddr⟩

/-- **Prefix chain (for PartFetch / PartMid).** Along the real prefix run to the fetch, step readiness holds at
`s4`, the PC, PSTATE, memory, configuration and fetch view are those of the cycle start, and `userFetchAddr` has set
`ShouldAdvanceIT = false`, `ShouldAdvanceSS = true`. -/
theorem prefix_chain_s3 (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc) (hbtt : BttNotReset s.regs) (s4 : State) (drawn : __InstrEnc × BitVec 32)
    (hreach : ReachFetch s s4 drawn) :
    StepReady s4 ∧ s4.regs._PC = s.regs._PC ∧ s4.regs.PSTATE = s.regs.PSTATE ∧ s4.mem = s.mem ∧
      (∀ va, Translate.cfgAt s4 va = Translate.cfgAt s va) ∧ (∀ va, fetchWord? s4 va = fetchWord? s va) ∧
      Register.ShouldAdvanceIT.get s4.regs = false ∧ Register.ShouldAdvanceSS.get s4.regs = true := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst s0
  have hStep0 : StepReady s := userReadyCycle_to_stepReady h.ready hbtt
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  rw [hs2] at hpref
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStep3 : StepReady s3 := by rw [hs3]; exact CyclePrefix.stepReady_Pipe s1 hStep1
  rw [userFetchAddr_run s3 hStep3.user.aarch64] at haddr
  have hs4 : s4 = W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s3) :=
    (EStateM.Result.ok.inj haddr).2.symm
  subst hs4
  have hRegs1 : s1.regs = s.regs := hSame1.1
  refine ⟨CycleAddress.stepReady_AdvanceSS _ _ (CycleAddress.stepReady_AdvanceIT _ _ hStep3), ?_, ?_, ?_, ?_, ?_,
    rfl, rfl⟩
  · change s3.regs._PC = s.regs._PC; rw [hs3]; exact show s1.regs._PC = s.regs._PC from congrArg Regs._PC hRegs1
  · change s3.regs.PSTATE = s.regs.PSTATE; rw [hs3]; exact show s1.regs.PSTATE = s.regs.PSTATE from congrArg Regs.PSTATE hRegs1
  · change s3.mem = s.mem; rw [hs3]; exact hSame1.2.1
  · intro va
    rw [cfgAt_AdvanceSS, cfgAt_AdvanceIT, hs3, CyclePrefix.cfgAt_Pipe]
    exact Translate.Proof.cfgAt_regs_only s s1 va hRegs1
  · intro va
    rw [fetchWord_AdvanceSS, fetchWord_AdvanceIT, hs3, fetchWord_Pipe]
    exact fetchWord_same hSame1 va

/-- Satisfiability of the hypotheses of `partPrefix_of_btt` (pilot ADD state, ct-1 `wS3HypBase`). -/
theorem partPrefix_of_btt_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (req : InterruptReq) (s0 s1 : State),
      S3HypBase inv s c acc ∧ BttNotReset s.regs ∧ cycleDraws s = .ok req s0 ∧
        TakePendingInterrupts req s0 = .ok false s1 := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, _, _, _, d, _, hDraws, hPend, -⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  exact ⟨wInv, _, witMappedCfg, witMappedAcc, req, s0, s1, wS3HypBase, wHyp.btt, hDraws, hPend⟩

example : True := by
  obtain ⟨inv, s, c, acc, req, s0, s1, h, hb, hd, hp⟩ := partPrefix_of_btt_sat
  have _ := partPrefix_of_btt inv s c acc h hb req s0 s1 hd hp
  trivial

end


end IsaWitness.Std.Cycle.Proof
