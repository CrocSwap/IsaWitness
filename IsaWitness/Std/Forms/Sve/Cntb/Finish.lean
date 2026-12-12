/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Sve.Cntb.Pred
public import IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem finish_run (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (finish imm4 pattern rd).run s =
      (do
        let count ← DecodePredCount pattern 8
        X_set rd.toNat 64 (integer_subrange (count *i (imm4.toNat + 1)) 63 0) : SailM Unit) s := by
  have count := decodePredCount_run s cfg pattern
  have lengthRegs (stream : Bool) :
      (BtiStep.bumpsState (lengthSites stream s.regs) s).regs = s.regs :=
    BtiStep.bumpsState_regs _ _
  have one (t : State) : BtiStep.bumpsState [1743] t = bumpState 1743 t := rfl
  cases mode : streaming s.regs <;>
    simp only [finish, testRegs, Prog.run_test, count, mode, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, GprResult.run, countValue, lengthRegs, one, bind, EStateM.bind] <;>
    first
    | simpa only [Regime.bump_regs, lengthRegs, countValue] using
        (SysTable.xSetSpec rd (countValue imm4 pattern s.regs)
          (bumpState 1743 (BtiStep.bumpsState (lengthSites false s.regs) s))).symm
    | simpa only [Regime.bump_regs, lengthRegs, countValue] using
        (SysTable.xSetSpec rd (countValue imm4 pattern s.regs)
          (bumpState 1743 (BtiStep.bumpsState (lengthSites true s.regs) s))).symm

theorem finish_returns (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State) :
    ∃ t, (finish imm4 pattern rd).run s = .ok () t ∧
      t.regs = Forms.AddSubShift.writeX64 rd (countValue imm4 pattern s.regs) s.regs := by
  let stream := streaming s.regs
  let after := BtiStep.bumpsState [1743] (BtiStep.bumpsState (lengthSites stream s.regs) s)
  have same : after.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)
  let value := countValue imm4 pattern after.regs
  let final := {after with regs := Forms.AddSubShift.writeX64 rd value after.regs}
  refine ⟨final, ?_, by simp only [final, value, same]⟩
  cases mode : streaming s.regs <;>
    simp only [finish, testRegs, Prog.run_test, mode, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, GprResult.run, stream, after, value, final, BtiStep.bumpsState_regs]

end IsaWitness.Std.Forms.Sve.Cntb
end
