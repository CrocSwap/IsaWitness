/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bIdleBits
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
private theorem low_zero (vl : Nat) (hv : vl ≤ 2048) (old : BitVec 2048) (upper : Bool) :
    (SimdReg.updatedZValue old (0 : BitVec vl) vl upper).extractLsb' 0 vl = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hr : i < 2048 := by omega
  have last : Sail.Int.toNatChecked ((vl : Int) - 1) = vl - 1 := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega)]
    omega
  have len : Sail.Int.toNatChecked (vl : Int) = vl := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega)]
    omega
  cases upper
  · simp only [SimdReg.updatedZValue, Bool.false_eq_true, ↓reduceIte,
      Sail.BitVec.castWidth_eq, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.shiftLeft_zero,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    have sz : Sail.Int.toNatChecked ((vl : Int) - 1) - 0 + 1 = vl := by omega
    have cast (m n : Nat) (hm : m = vl) (hn : n = vl) :
        Sail.BitVec.castWidth (m := m) (0#n) = 0 := by
      subst m n
      rw [Sail.BitVec.castWidth_eq]
      rfl
    simp [hr,show i < Sail.Int.toNatChecked ((vl : Int) - 1) + 1 by omega]
    rw [cast _ _ (by omega) len]
    simp
  · simp [SimdReg.updatedZValue, BitVec.zeroExtend, hi]

public theorem write_idle (s : State) (dst : Fin 32) (vl : Nat) (hv : vl ≤ 2048) :
    ∃ t, (Write.writeZ dst (0 : BitVec vl)).run s = .ok () t ∧ t.mem = s.mem ∧
      t.regs._Z[dst].extractLsb' 0 vl = 0 := by
  have store (ks : List Nat) :
      ∃ t, (SimdReg.store dst (fun _ => (0 : BitVec vl)) vl).run (BtiStep.bumpsState ks s) = .ok () t ∧
        t.mem = s.mem ∧ t.regs._Z[dst].extractLsb' 0 vl = 0 := by
    let q := BtiStep.bumpsState ks s
    obtain ⟨z, took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
    unfold q at took
    simp only [SimdReg.store, SimdReg.storeWith, Prog.run_choose, took]
    refine ⟨_,rfl,(bumps_mem ks s).1,?_⟩
    simp [SimdReg.updateZ]
    exact low_zero vl hv _ _
  simp only [Write.writeZ, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run] <;> exact store _

end IsaWitness.Chip.GB10.Ld1bRegistry
