/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.St1bBi

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Bytes LdstKit UserView
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem sve_active_zero (p : Nat) (w i : Int) : Mask.active (0 : BitVec p) w i = false := by
  have bit (j : Nat) : Sail.BitVec.access (0 : BitVec p) j = 0#1 := by
    unfold Sail.BitVec.access
    by_cases hj : j < p
    · simp [getElem!_pos, hj]
    · rw [getElem!_neg (0 : BitVec p) j hj]
      rfl
  simp only [Mask.active, Mask.atBit]
  rw [bit]
  rfl

theorem sve_anyActive_zero (p : Nat) (w : Int) : Mask.anyActive (0 : BitVec p) w = false := by
  have noHit (n : Nat) (i step : Int) :
      Mask.scan (Mask.activeIndex (0 : BitVec p) w) step n i = none := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [Mask.scan, Mask.activeIndex, sve_active_zero, Bool.false_eq_true, ite_false]
      exact ih _
  rw [Mask.anyActive]
  rw [noHit]
  rfl

variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

namespace St1bBi

def idleMask (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r) (width x) = false

def zeroMask (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r = 0

omit pr pa pl pd in
theorem zeroIdle {x : Fields} {vl : Nat} {r : Regs} (h : zeroMask x vl r) : idleMask x vl r := by
  unfold zeroMask at h
  unfold idleMask
  rw [h, sve_anyActive_zero]

theorem idleCut (x : Fields) (vl : Nat) (s : State) (idle : idleMask x vl s.regs) :
    ∃ u, u = {s with choiceOcc := u.choiceOcc} ∧
      ((finish x vl).run s = .ok () u ∨
      (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
        (finish x vl).run s = AArch64_SPAlignmentFault () u)) := by
  obtain ⟨u, seed, same, cut⟩ := finishCut x vl s
  refine ⟨u, same, ?_⟩
  rcases cut with run | fault
  · have valid : width x ∈ [8,16,32,64] :=
      (by decide : ∀ q : BitVec 2,
        Sail.Int.toNatChecked (Int.shiftl 8 q.toNat) ∈ [8,16,32,64]) x.size
    left
    rw [run, transfer, lanes, sve_inactive_store _ _ _ _ _ valid idle]
    rfl
  · exact .inr fault

end St1bBi
end IsaWitness.Std.SveV1
