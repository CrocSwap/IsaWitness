/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.Cntb.Elements
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs
public import IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
public section

theorem writeP_returns {n : Nat} (pd : Fin 16) (v : BitVec n) (s : State) :
    ∃ (t : State) (value : BitVec 256), (Write.writeP pd v).run s = .ok () t ∧
      t.regs = Write.updateP pd value s.regs := by
  let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have first : (Write.writeP pd v).run s = (Write.storeP pd v).run a := by
    cases hs : streaming s.regs <;>
      simp only [Write.writeP,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,a]
  rw [first, Write.storeP, Prog.run_choose]
  obtain ⟨z,hz⟩ := undef_pure .bool trivial (nextLabel 514 a) (bumpState 514 a)
  rw [hz]
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  refine ⟨_,Write.predicateValue a.regs._P[pd] v z,rfl,?_⟩
  exact congrArg (Write.updateP pd _) ar

theorem ptrue_finish_returns (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State) :
    ∃ (t : State) (value : BitVec 256), (Ptrue.finish pd vl width pat).run s = .ok () t ∧
      t.regs = Write.updateP pd value s.regs ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧
      t.regs.BTypeNext = s.regs.BTypeNext ∧ t.regs.PSTATE = s.regs.PSTATE := by
  let k := lengthSites (streaming s.regs) s.regs
  let a := bumpState 1743 (BtiStep.bumpsState k s)
  let b := bumpState 5414 a
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let count := Cntb.elements (Int.ediv vl width) pat
  obtain ⟨init,hi⟩ := undef_pure (.bits n) trivial (nextLabel 5414 a) b
  have first : (Ptrue.finish pd vl width pat).run s = (Ptrue.generate pd n lanes size count).run a := by
    cases hs : streaming s.regs <;>
      simp only [Ptrue.finish,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,Prog.run_bump,a,k,n,lanes,size,count]
  obtain ⟨t,v,ok,regs⟩ := writeP_returns pd (Fill.fill lanes (Ptrue.pbit size count) init) b
  have br : b.regs = s.regs := BtiStep.bumpsState_regs k s
  rw [br] at regs
  refine ⟨t,v,?_,regs,?_⟩
  · rw [first,Ptrue.generate,Prog.run_choose,hi]
    exact ok
  · rw [regs]
    exact ⟨rfl,rfl,rfl⟩

end
end IsaWitness.Chip.GB10
