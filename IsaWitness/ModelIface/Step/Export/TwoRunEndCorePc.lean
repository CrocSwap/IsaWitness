/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleEnd.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

private theorem addInt_four (pc : BitVec 64) :
    Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int 32 8)) 63 0 = pc + 4#64 := by
  have hdiv : fdiv_int 32 8 = (4 : Int) := by decide
  rw [hdiv]
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.addInt, BitVec.ofInt_ofNat]
  ext i hi
  simp

private theorem itAdv_pc (r : Regs) : (itAdv r)._PC = r._PC := by
  unfold itAdv
  split <;> rfl

/-- When no branch was taken and the instruction encoding is A64, `endCoreFn` advances `_PC`
by `4#64`. -/
theorem endCoreFn_pc_a64 (r : Regs)
    (hnb : Register.__BranchTaken.get r = false)
    (ha64 : Register.__ThisInstrEnc.get r = __InstrEnc.__A64) :
    (endCoreFn r)._PC = r._PC + 4#64 := by
  have h1 : (endIGPf r).__BranchTaken = false := hnb
  have h2 : (endBTf (endIGPf r)).__BranchTaken = false := by
    unfold endBTf; dsimp only; split <;> exact h1
  have h3 : (endBTf (endIGPf r)).__ThisInstrEnc = __InstrEnc.__A64 := by
    unfold endBTf; dsimp only; split <;> exact ha64
  have h4 : (endBTf (endIGPf r))._PC = r._PC := by
    unfold endBTf; dsimp only; split <;> rfl
  have h5 : (endPCf (endBTf (endIGPf r)))._PC = r._PC + 4#64 := by
    unfold endPCf
    have hnb' : Register.__BranchTaken.get (endBTf (endIGPf r)) = false := h2
    have hnt16 :
        (Register.__ThisInstrEnc.get (endBTf (endIGPf r)) == __InstrEnc.__T16) = false := by
      change ((endBTf (endIGPf r)).__ThisInstrEnc == __InstrEnc.__T16) = false
      rw [h3]; decide
    rw [hnb', hnt16]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, h4]
    exact addInt_four r._PC
  change (endITf (endPCf (endBTf (endIGPf r))))._PC = _
  unfold endITf
  split
  · rw [itAdv_pc]; exact h5
  · exact h5

end IsaWitness.ModelIface.Step.TwoRun
