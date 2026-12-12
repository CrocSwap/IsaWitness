/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.Cntb.Elements
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs
public import IsaWitness.Chip.GB10.PtruePredicate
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
namespace IsaWitness.Chip.GB10.PtrueRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

public theorem finish_ok (s : State) :
    ∃ (t : State) (z : Bool), (Ptrue.finish 0 128 64 31).run s = .ok () t ∧
      t.regs = Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 z) s.regs := by
  let k := lengthSites (streaming s.regs) s.regs
  let a := bumpState 1743 (BtiStep.bumpsState k s)
  let b := bumpState 5414 a
  obtain ⟨init,hi⟩ := undef_pure (.bits 16) trivial (nextLabel 5414 a) b
  have first : (Ptrue.finish 0 128 64 31).run s = (Ptrue.generate 0 16 2 8 2).run a := by
    cases hs : streaming s.regs <;>
      simp only [Ptrue.finish,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,Prog.run_bump,a,k,
        show Sail.Int.toNatChecked (Int.ediv (↑(128 : Nat)) 8) = 16 by decide +kernel,
        show Sail.Int.toNatChecked (Int.ediv (↑(128 : Nat)) (↑(64 : Nat))) = 2 by decide +kernel,
        show Sail.Int.toNatChecked (Int.ediv (↑(64 : Nat)) 8) = 8 by decide +kernel,
        show Cntb.elements (Int.ediv (↑(128 : Nat)) (↑(64 : Nat))) 31 = 2 by decide +kernel]
  obtain ⟨t,z,ok,regs⟩ := write_ok b
  have br : b.regs = s.regs := BtiStep.bumpsState_regs k s
  rw [br] at regs
  refine ⟨t,z,?_,regs⟩
  rw [first,Ptrue.generate,Prog.run_choose,hi]
  change (Write.writeP 0 (Fill.fill 2 (Ptrue.pbit 8 2) init)).run b = _
  rw [filled,ok]

end IsaWitness.Chip.GB10.PtrueRegistry
