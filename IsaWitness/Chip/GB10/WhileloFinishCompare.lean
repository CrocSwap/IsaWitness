/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloCompare
public import IsaWitness.Chip.GB10.WhileloWrite
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo
namespace IsaWitness.Chip.GB10.WhileloBits
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

public theorem finish_compare (pd : Fin 16) (vl : Nat) (rn rm : BitVec 5) (s t : State)
    (ran : (finish pd vl 8 64 rn rm).run s = .ok () t) :
    (∃ value, t.regs = Write.updateP pd value (Forms.AddSubImm.setNZCV
      (flags (Sail.BitVec.castWidth (Ones (n := vl / 8)))
        (generate (vl / 8) 1 (operand 64 rn s.regs) (operand 64 rm s.regs) (0 : BitVec (vl / 8))) 8) s.regs)) ∧
    t.mem = s.mem ∧ t.tags = s.tags ∧
    ∀ j : Nat, j < vl / 8 → j < 256 →
      t.regs._P[pd].getLsbD j =
        decide ((operand 64 rn s.regs).toNat + j < (operand 64 rm s.regs).toNat) := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let a := bumpState 5232 s
  let ks := List.replicate n 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := generate n 1 (operand 64 rn s.regs) (operand 64 rm s.regs) init
  rw [finish,Prog.run_peek,Prog.run_peek,Prog.run_choose,hi] at ran
  change (Prog.skip (fun _ => ks) (commit pd 8 v)).run a = .ok () t at ran
  rw [Prog.run_skip,commit,Prog.run_setRegs] at ran
  let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) v 8
  obtain ⟨⟨value,regs⟩,mem,tags,low⟩ := write_low pd v
    {b with regs := Forms.AddSubImm.setNZCV nz b.regs} t ran
  have br : b.regs = s.regs := BtiStep.bumpsState_regs ks a
  have len : n = vl / 8 := by
    change Sail.Int.toNatChecked ((vl : Int) / 8) = _
    rw [show (vl : Int) / 8 = ((vl / 8 : Nat) : Int) by exact (Int.natCast_ediv vl 8).symm]
    have cast (x : Nat) : Sail.Int.toNatChecked (x : Int) = x := by simp [Sail.Int.toNatChecked]
    exact cast _
  have flagEq : nz = flags (Sail.BitVec.castWidth (Ones (n := vl / 8)))
      (generate (vl / 8) 1 (operand 64 rn s.regs) (operand 64 rm s.regs) (0 : BitVec (vl / 8))) 8 := by
    rw [← len]
    have clean : v = generate n 1 (operand 64 rn s.regs) (operand 64 rm s.regs) (0 : BitVec n) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j below
      exact (generate_compare _ _ init j below).trans (generate_compare _ _ _ j below).symm
    unfold nz
    rw [clean]
  refine ⟨⟨value,?_⟩,mem.trans (frame ks a).1,tags.trans (frame ks a).2.2,?_⟩
  · change t.regs = Write.updateP pd value (Forms.AddSubImm.setNZCV nz b.regs) at regs
    rw [br,flagEq] at regs
    exact regs
  intro j hj small
  have below : j < n := len.symm ▸ hj
  exact (low j below small).trans (generate_compare _ _ _ _ below)

end IsaWitness.Chip.GB10.WhileloBits
