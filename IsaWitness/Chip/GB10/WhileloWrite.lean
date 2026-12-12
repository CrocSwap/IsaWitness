/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10.WhileloBits
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem predicate_low {n : Nat} (old : BitVec 256) (v : BitVec n) (b : Bool) (j : Nat)
    (hj : j < n) (bound : j < 256) :
    (Write.predicateValue old v b).getLsbD j = v.getLsbD j := by
  cases b
  · have aux (hi : Nat) (h : hi + 1 = n) :
        (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old hi 0
          (Sail.BitVec.castWidth v)) : BitVec 256) = Sail.BitVec.updateSubrange' old 0 n v := by
      subst n
      simp [Sail.BitVec.updateSubrange,Sail.BitVec.castWidth]
    have h : Sail.Int.toNatChecked ((n : Int) - 1) + 1 = n := by
      unfold Sail.Int.toNatChecked
      split <;> omega
    change (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old (Sail.Int.toNatChecked ((n : Int) - 1)) 0
      (Sail.BitVec.castWidth v)) : BitVec 256).getLsbD j = _
    rw [aux _ h]
    simp [Sail.BitVec.updateSubrange',bound,hj]
  · simp [Write.predicateValue,bound]

public theorem write_low {n : Nat} (pd : Fin 16) (v : BitVec n) (s t : State)
    (ran : (Write.writeP pd v).run s = .ok () t) :
    (∃ value, t.regs = Write.updateP pd value s.regs) ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
    ∀ j : Nat, j < n → j < 256 → t.regs._P[pd].getLsbD j = v.getLsbD j := by
  let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have first : (Write.writeP pd v).run s = (Write.storeP pd v).run a := by
    cases hs : streaming s.regs <;>
      simp only [Write.writeP,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,a]
  rw [first, Write.storeP, Prog.run_choose] at ran
  obtain ⟨z,hz⟩ := undef_pure .bool trivial (nextLabel 514 a) (bumpState 514 a)
  rw [hz] at ran
  have value : t.regs = Write.updateP pd (Write.predicateValue a.regs._P[pd] v z) a.regs := by
    cases ran
    rfl
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  refine ⟨⟨_,value.trans (congrArg (Write.updateP pd _) ar)⟩,?_,?_,?_⟩
  · cases ran; exact (frame (lengthSites (streaming s.regs) s.regs) s).1
  · cases ran; exact (frame (lengthSites (streaming s.regs) s.regs) s).2.2
  intro j hj bound
  rw [value]
  simpa [Write.updateP] using predicate_low a.regs._P[pd] v z j hj bound

end IsaWitness.Chip.GB10.WhileloBits
