/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.PtrueFinishReturns
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000
public section

private theorem whilelo_commit_returns {n : Nat} (pd : Fin 16) (width : Nat) (v : BitVec n) (s : State) :
    ∃ (t : State) (flags : BitVec 4) (value : BitVec 256),
      (Whilelo.commit pd width v).run s = .ok () t ∧
      t.regs = Write.updateP pd value (Forms.AddSubImm.setNZCV flags s.regs) := by
  let nzcv := Whilelo.flags (Sail.BitVec.castWidth (Ones (n := n))) v width
  obtain ⟨t,value,ok,regs⟩ := writeP_returns pd v {s with regs := Forms.AddSubImm.setNZCV nzcv s.regs}
  exact ⟨t,nzcv,value,ok,regs⟩

/-- Every WHILELO finish writes only NZCV and the destination predicate.
Both branch fields survive even for arbitrary vector length and operands. -/
theorem whilelo_finish_returns (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State) :
    ∃ (t : State) (flags : BitVec 4) (value : BitVec 256),
      (Whilelo.finish pd vl w r rn rm).run s = .ok () t ∧
      t.regs = Write.updateP pd value (Forms.AddSubImm.setNZCV flags s.regs) ∧
      t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧ t.regs.BTypeNext = s.regs.BTypeNext := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let a := bumpState 5232 s
  let ks := List.replicate lanes 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := Whilelo.generate lanes size (Whilelo.operand r rn s.regs) (Whilelo.operand r rm s.regs) init
  obtain ⟨t,flags,value,ok,regs⟩ := whilelo_commit_returns pd w v b
  have br : b.regs = s.regs := BtiStep.bumpsState_regs ks a
  rw [br] at regs
  refine ⟨t,flags,value,?_,regs,?_⟩
  · rw [Whilelo.finish,Prog.run_peek,Prog.run_peek,Prog.run_choose,hi]
    change (Prog.skip (fun _ => ks) (Whilelo.commit pd w v)).run a = _
    rw [Prog.run_skip]
    exact ok
  · rw [regs]
    exact ⟨rfl,rfl⟩

end
end IsaWitness.Chip.GB10
