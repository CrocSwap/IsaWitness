/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunInterruptEntryInterruptedAfterReturn

/-! From the list of registers that a return cycle writes to what the state after it keeps. -/

open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt.Entry.Interrupted.AfterReturn
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std.SveV1 IsaWitness.Std.Release IsaWitness.Std.Regime
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CycleKeepsUser
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem setBack {K V : Type} [DecidableEq K] (m : RegMap K V) (k : K) (v : V) :
    (m.set k v).set k (m k) = m := by
  funext j; by_cases h : j = k <;> simp [RegMap.set, h]

theorem setSame {K V : Type} [DecidableEq K] (m : RegMap K V) (k : K) (v : V) : m.set k v k = v := by
  simp [RegMap.set]

theorem e4 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__BranchTaken.set v r) = Register._EDSCR.get r := rfl
theorem e5 (v : BranchType) (r : Regs) : Register._EDSCR.get (Register.Branchtypetaken.set v r) = Register._EDSCR.get r := rfl
theorem e6 (v : BitVec 1) (r : Regs) : Register._EDSCR.get (Register.EventRegister.set v r) = Register._EDSCR.get r := rfl
theorem b6 (v : BitVec 1) (r : Regs) : (Register.EventRegister.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e7 (v : BitVec 32) (r : Regs) : Register._EDSCR.get (Register.__ThisInstr.set v r) = Register._EDSCR.get r := rfl
theorem b7 (v : BitVec 32) (r : Regs) : (Register.__ThisInstr.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e8 (v : __InstrEnc) (r : Regs) : Register._EDSCR.get (Register.__ThisInstrEnc.set v r) = Register._EDSCR.get r := rfl
theorem b8 (v : __InstrEnc) (r : Regs) : (Register.__ThisInstrEnc.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e9 (v : BitVec 4) (r : Regs) : Register._EDSCR.get (Register.__currentCond.set v r) = Register._EDSCR.get r := rfl
theorem b9 (v : BitVec 4) (r : Regs) : (Register.__currentCond.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e10 (v : Int) (r : Regs) : Register._EDSCR.get (Register.SEE.set v r) = Register._EDSCR.get r := rfl
theorem b10 (v : Int) (r : Regs) : (Register.SEE.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e11 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.InGuardedPage.set v r) = Register._EDSCR.get r := rfl
theorem b11 (v : Bool) (r : Regs) : (Register.InGuardedPage.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e12 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__InstructionStep.set v r) = Register._EDSCR.get r := rfl
theorem b12 (v : Bool) (r : Regs) : (Register.__InstructionStep.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e13 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.__ExclusiveMonitorSet.set v r) = Register._EDSCR.get r := rfl
theorem b13 (v : Bool) (r : Regs) : (Register.__ExclusiveMonitorSet.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e14 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.ShouldAdvanceIT.set v r) = Register._EDSCR.get r := rfl
theorem b14 (v : Bool) (r : Regs) : (Register.ShouldAdvanceIT.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e15 (v : Bool) (r : Regs) : Register._EDSCR.get (Register.ShouldAdvanceSS.set v r) = Register._EDSCR.get r := rfl
theorem b15 (v : Bool) (r : Regs) : (Register.ShouldAdvanceSS.set v r).Branchtypetaken = r.Branchtypetaken := rfl
theorem e16 (v : BitVec 2) (r : Regs) : Register._EDSCR.get (Register.BTypeNext.set v r) = Register._EDSCR.get r := rfl
theorem b16 (v : BitVec 2) (r : Regs) : (Register.BTypeNext.set v r).Branchtypetaken = r.Branchtypetaken := rfl

theorem edscr_set (ed : BitVec 32) (q : Regs) :
    Register._EDSCR.get (Register._EDSCR.set ed q) = ed := by
  change (q.bank_BitVec_32.set ._EDSCR ed) ._EDSCR = ed
  exact setSame q.bank_BitVec_32 ._EDSCR ed

end IsaWitness.Release.Export.Interrupt.Entry.Interrupted.AfterReturn
