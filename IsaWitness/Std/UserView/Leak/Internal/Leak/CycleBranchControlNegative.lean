/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.UserView.Leak.Internal.LeakKey
public import IsaWitness.Std.Forms.Branch.Bundle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Branch.ConditionalCore
import all IsaWitness.Std.Forms.Branch.BCond
import all IsaWitness.Std.Forms.Branch.CompareCore
import all IsaWitness.Std.Forms.Branch.BitTestCore
import all IsaWitness.Std.Forms.Branch.IndirectCore
import all IsaWitness.Std.Forms.Branch.IndirectCall
import all IsaWitness.Std.Forms.Branch.ReturnCore

public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- In the released B.cond program, EQ consumes Z. The public register
keys agree, while the actual test selects opposite continuations. -/
theorem bCondEq_controlDependsOnUser (s : State) :
    ¬ PublicControlProg (BCond.exec.prog ⟨1#19, 0#4⟩) := by
  intro proof
  let yes := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with Z := 1#1}}}
  let no := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with Z := 0#1}}}
  have same : UserContentRegsEq yes.regs no.regs := userContentRegsEq_of_key (d := s.regs) rfl
  change PublicControlProg (Cond.program 0#4 1#19) at proof
  unfold Cond.program SimdAccess.testRegs at proof
  have equal := proof.1 yes no same
  change (true = false) at equal
  cases equal


private def withX0 (s : State) (value : BitVec 64) : State :=
  {s with regs := {s.regs with gpr := s.regs.gpr.set 0 value}}

private theorem withX0_agree (s : State) (a b : BitVec 64) :
    UserContentRegsEq (withX0 s a).regs (withX0 s b).regs :=
  userContentRegsEq_of_key (d := s.regs) rfl

private theorem withX0_reads (s : State) (a : BitVec 64) :
    Compare.gprValue 0 (withX0 s a).regs = a := by
  simp [Compare.gprValue, withX0]

/-- The exact CBZ and CBNZ tests can distinguish equal-public states
whose X0 values differ. -/
theorem compareBranch_controlDependsOnUser (s : State) (isZero : Bool) :
    ¬ PublicControlProg (Compare.program isZero 1#1 0#5 1#19) := by
  intro proof
  unfold Compare.program SimdAccess.testRegs at proof
  have equal := proof.1 (withX0 s 0) (withX0 s 1) (withX0_agree s 0 1)
  change (ArmFull.Functions.IsZero (Compare.operand 1#1 0 (withX0 s 0).regs) == isZero) =
    (ArmFull.Functions.IsZero (Compare.operand 1#1 0 (withX0 s 1).regs) == isZero) at equal
  unfold Compare.operand at equal
  rw [withX0_reads, withX0_reads] at equal
  cases isZero <;> exact Bool.noConfusion equal

/-- Testing bit zero of X0 can distinguish an equal-public pair for
either sense of TBZ or TBNZ. -/
theorem testBitBranch_controlDependsOnUser (s : State) (value : BitVec 1) :
    ¬ PublicControlProg (BitTest.program value 0#1 0#5 0#5 1#14) := by
  intro proof
  unfold BitTest.program SimdAccess.testRegs at proof
  have equal := proof.1 (withX0 s 0) (withX0 s 1) (withX0_agree s 0 1)
  change BitTest.bitMatches value 0#1 0#5 (Compare.operand 0#1 0 (withX0 s 0).regs) =
    BitTest.bitMatches value 0#1 0#5 (Compare.operand 0#1 0 (withX0 s 1).regs) at equal
  unfold Compare.operand at equal
  rw [withX0_reads, withX0_reads] at equal
  rcases Forms.AddSubImm.bit1_cases value with rfl | rfl <;> exact Bool.noConfusion equal

private theorem readBranchTarget_controlDependsOnUser (s : State) (k : BitVec 64 → Prog) :
    ¬ PublicControlProg (.peek (Compare.gprValue 0) k) := by
  intro proof
  have equal := proof.1 _ _ (withX0_agree s 4 8)
  rw [withX0_reads, withX0_reads] at equal
  exact (by decide : (4#64) ≠ 8#64) equal

theorem branchRegister_controlDependsOnUser (s : State) :
    ¬ PublicControlProg (Indirect.program 0#5) := by
  intro proof
  exact readBranchTarget_controlDependsOnUser s _ proof

theorem branchLinkRegister_controlDependsOnUser (s : State) :
    ¬ PublicControlProg (Indirect.callProgram 0#5) := by
  intro proof
  exact readBranchTarget_controlDependsOnUser s _ proof

theorem returnRegister_controlDependsOnUser (s : State) :
    ¬ PublicControlProg (Return.program 0#5) := by
  intro proof
  exact readBranchTarget_controlDependsOnUser s _ proof


end IsaWitness.Std.Leak
end
