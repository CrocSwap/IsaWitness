/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.Forms.Branch.Bundle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.Forms.Branch.ConditionalCore
import all IsaWitness.Std.Forms.Branch.CompareCore
import all IsaWitness.Std.Forms.Branch.BitTestCore
import all IsaWitness.Std.Forms.Branch.IndirectCore
import all IsaWitness.Std.Forms.Branch.IndirectCall
import all IsaWitness.Std.Forms.Branch.ReturnCore

public section
namespace IsaWitness.Std.Leak
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Forms.Branch
set_option autoImplicit false
set_option maxHeartbeats 180000

/-- Agreement on the decoded operand used at the branch decision or target read. -/
def PublicBranchInputs {α : Type} (read : Regs → α) (left right : State) : Prop :=
  read left.regs = read right.regs

theorem PublicBranchInputs.intro {α : Type} {read : Regs → α} {left right : State}
    (h : read left.regs = read right.regs) : PublicBranchInputs read left right := h

theorem PublicBranchInputs.eq {α : Type} {read : Regs → α} {left right : State}
    (h : PublicBranchInputs read left right) : read left.regs = read right.regs := h

theorem PublicBranchInputs.decodePrefix {α : Type} {read : Regs → α} {left right : State}
    (see : Int) (sites : List Nat)
    (unchanged : ∀ r, read (Register.SEE.set see r) = read r)
    (h : PublicBranchInputs read left right) :
    PublicBranchInputs read
      (BtiStep.bumpsState sites {left with regs := Register.SEE.set see left.regs})
      (BtiStep.bumpsState sites {right with regs := Register.SEE.set see right.regs}) := by
  apply PublicBranchInputs.intro
  simp only [BtiStep.bumpsState_regs, unchanged]
  exact h.eq

/-- B.cond consumes the result of the decoded condition's NZCV test. -/
theorem cond_run_of_publicInputs (cond : BitVec 4) (imm : BitVec 19) (left right : State)
    (publicInputs : PublicBranchInputs (fun r => Forms.Conditional.holds cond r.PSTATE) left right) :
    (Cond.program cond imm).run right =
      if Forms.Conditional.holds cond left.regs.PSTATE then
        (Prog.peek (Cond.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run (bumpState 669 right)
      else Cond.notTaken.run (bumpState 669 right) := by
  unfold Cond.program SimdAccess.testRegs
  simp only [Prog.run_bump, Prog.run_test]
  exact congrArg (fun (selected : Bool) => if selected then
    (Prog.peek (Cond.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run (bumpState 669 right)
    else Cond.notTaken.run (bumpState 669 right)) publicInputs.eq.symm

/-- CBZ and CBNZ consume only the selected register at the decoded width. -/
theorem compare_run_of_publicInputs (iszero : Bool) (sf : BitVec 1) (rt : BitVec 5)
    (imm : BitVec 19) (left right : State)
    (publicInputs : PublicBranchInputs (Compare.operand sf rt.toNat) left right) :
    (Compare.program iszero sf rt imm).run right =
      if IsZero (Compare.operand sf rt.toNat left.regs) == iszero then
        (Prog.peek (Compare.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run right
      else Cond.notTaken.run right := by
  unfold Compare.program SimdAccess.testRegs
  simp only [Prog.run_test]
  exact congrArg (fun (operand : BitVec (Compare.size sf)) => if IsZero operand == iszero then
    (Prog.peek (Compare.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run right
    else Cond.notTaken.run right) publicInputs.eq.symm

/-- TBZ and TBNZ consume only the decoded bit test. -/
theorem bitTest_run_of_publicInputs (value b5 : BitVec 1) (b40 rt : BitVec 5)
    (imm : BitVec 14) (left right : State)
    (publicInputs : PublicBranchInputs
      (fun r => BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat r)) left right) :
    (BitTest.program value b5 b40 rt imm).run right =
      if BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat left.regs) then
        (Prog.peek (BitTest.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run right
      else Cond.notTaken.run right := by
  unfold BitTest.program SimdAccess.testRegs
  simp only [Prog.run_test]
  exact congrArg (fun (selected : Bool) => if selected then
    (Prog.peek (BitTest.target imm) (fun addr => branchProg addr .BranchType_DIR true)).run right
    else Cond.notTaken.run right) publicInputs.eq.symm

theorem indirect_run_of_publicInputs (rn : BitVec 5) (left right : State)
    (publicInputs : PublicBranchInputs (Indirect.target rn) left right) :
    (Indirect.program rn).run right =
      (Indirect.takeTarget rn (Indirect.target rn left.regs)).run (bumpState 4004 right) := by
  unfold Indirect.program
  simp only [Prog.run_bump, Prog.run_peek]
  exact congrArg (fun address => (Indirect.takeTarget rn address).run (bumpState 4004 right)) publicInputs.eq.symm

theorem indirectCall_run_of_publicInputs (rn : BitVec 5) (left right : State)
    (publicInputs : PublicBranchInputs (Indirect.target rn) left right) :
    (Indirect.callProgram rn).run right =
      (Indirect.pushThenLink (Indirect.target rn left.regs)).run (bumpState 4004 right) := by
  calc
    _ = (Prog.peek (Indirect.target rn) Indirect.pushThenLink).run (bumpState 4004 right) :=
      Prog.run_bump 4004 _ right
    _ = (Indirect.pushThenLink (Indirect.target rn right.regs)).run (bumpState 4004 right) :=
      Prog.run_peek (Indirect.target rn) Indirect.pushThenLink _
    _ = _ := congrArg (fun (address : BitVec 64) =>
      (Indirect.pushThenLink address).run (bumpState 4004 right)) publicInputs.eq.symm

theorem return_run_of_publicInputs (rn : BitVec 5) (left right : State)
    (publicInputs : PublicBranchInputs (Compare.gprValue rn.toNat) left right) :
    (Return.program rn).run right =
      (Return.targetCheck (Compare.gprValue rn.toNat left.regs)).run (bumpState 4004 right) := by
  calc
    _ = (Prog.peek (Compare.gprValue rn.toNat) Return.targetCheck).run (bumpState 4004 right) :=
      Prog.run_bump 4004 _ right
    _ = (Return.targetCheck (Compare.gprValue rn.toNat right.regs)).run (bumpState 4004 right) :=
      Prog.run_peek (Compare.gprValue rn.toNat) Return.targetCheck _
    _ = _ := congrArg (fun (address : BitVec 64) =>
      (Return.targetCheck address).run (bumpState 4004 right)) publicInputs.eq.symm

end IsaWitness.Std.Leak
end
