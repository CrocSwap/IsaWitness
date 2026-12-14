/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Prefix
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
import IsaWitness.ModelIface.Step.CyclePrefixDefs
import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run

public section
noncomputable section

/-! [P] (D903): Proves `ModelIface.Step.S3Prefix.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.S3Prefix
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Kit.BitFieldSummary

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]

private theorem updateSameSlice {w : Nat} (x : BitVec w) (start len : Nat) :
    Sail.BitVec.updateSubrange' x start len (BitVec.slice x start len) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases before : i < start
  · exact getLsbD_update_below _ _ _ _ before
  · by_cases after : start + len ≤ i
    · exact getLsbD_update_above _ _ _ _ after
    · have lower : start ≤ i := by omega
      have inside : i - start < len := by omega
      have back : start + (i - start) = i := by omega
      simp [Sail.BitVec.updateSubrange', BitVec.slice, hi, inside, back]
      cases x[i] <;> simp

private theorem pipeChannel (r : Regs) :
    BitVec.slice (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) 29 2 =
      BitVec.slice (Register.MDCCSR_EL0.get r) 29 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have few : i = 0 ∨ i = 1 := by omega
  rcases few with rfl | rfl <;>
    simp [BitVec.slice, _update_EDSCR_Type_PipeAdv, Exception.edscrB,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem pipeWrite_run (s : State) :
    EDSCR_write (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s =
      .ok () (W CyclePrefix.pipeRegister () s) := by
  have same := updateSameSlice (Register.MDCCSR_EL0.get s.regs) 29 2
  change Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) =
      Register.MDCCSR_EL0.get s.regs at same
  have setSelf : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s.regs) s.regs = s.regs := by
    simp [Register.MDCCSR_EL0, Regs.ref_BitVec_64, UserView.LocAlg.regmap_set_self]
  unfold EDSCR_write
  simp only [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    pipeChannel, same, setSelf]
  rfl

private theorem userPrefix_state_pf {s t : State} {v : __InstrEnc × BitVec 32}
    (hz : EdesrZero s.regs) (result : userPrefix s = .ok v t) :
    t = W CyclePrefix.pipeRegister () s := by
  change StepInt.userPrefix s = .ok v t at result
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at result
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts.edscr_read_run,
    pipeWrite_run, PreSail.readReg_apply, EStateM.Result.ok.injEq] at result
  exact result.2.symm

private theorem resetCheck_notReset (s : State) (h : BttNotReset s.regs) :
    resetCheck s = .ok () s := by
  unfold BttNotReset at h
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases hx : s.regs.Branchtypetaken <;> first | exact absurd hx h | rfl
  simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]

theorem partPrefix_step_pf (s : State) (hStep0 : StepReady s) (req : InterruptReq)
    (s0 s1 : State) (hdraws : cycleDraws s = .ok req s0)
    (hpend : TakePendingInterrupts req s0 = .ok false s1) :
    ∃ s2 drawn s3 s4,
      resetCheck s1 = .ok () s2 ∧
      userPrefix s2 = .ok drawn s3 ∧
      userFetchAddr s3 = .ok s.regs._PC s4 := by
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  obtain ⟨drawn, s3, hPref⟩ := userPrefix_ok s1 hStep1.off hStep1.cycle.edesrZero
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    userPrefix_state_pf hStep1.cycle.edesrZero hPref
  have hAddr := userFetchAddr_run s3 (by rw [hs3]; exact hStep1.user.aarch64)
  have hpcW : (W CyclePrefix.pipeRegister () s1).regs._PC = s1.regs._PC := rfl
  have hpc : s3.regs._PC = s0.regs._PC := by rw [hs3, hpcW, hSame1.1]
  exact ⟨s1, drawn, s3, _, resetCheck_notReset s1 hStep1.btt, hPref, hpc ▸ hAddr⟩

end IsaWitness.ModelIface.Step.S3Prefix
