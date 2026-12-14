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

def guarded (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  idleMask x vl r ∨ (x.rn.toNat = 31 ∧ spBad r = true)

theorem guardedCut (x : Fields) (vl : Nat) (s : State) (guard : guarded x vl s.regs) :
    ∃ u, u = {s with choiceOcc := u.choiceOcc} ∧
      ((finish x vl).run s = .ok () u ∨
        (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
          (finish x vl).run s = AArch64_SPAlignmentFault () u)) := by
  by_cases idle : idleMask x vl s.regs
  · exact idleCut x vl s idle
  obtain ⟨sp, bad⟩ := guard.resolve_left idle
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  unfold finish
  rw [pr.run_choose]
  obtain ⟨b,hb⟩ : ∃ v, Undef.run (.bits 64) (nextLabel 6698 s) (bumpState 6698 s) =
      .ok v (bumpState 6698 s) := ⟨_,rfl⟩
  rw [hb]
  dsimp only
  generalize h : bumpState 6698 s = t
  have same : t = {s with choiceOcc := t.choiceOcc} := by rw [← h]; rfl
  obtain ⟨u,eu,eq⟩ := sizedEntry (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (fun m => .choose 6699 (.bits vl) fun init => access x m init b) t
  rw [eq, show t.regs = s.regs from congrArg (·.regs) same]
  obtain ⟨init,hi⟩ := bitsEntry 6699 (access x mask · b) u
  rw [hi]
  let y := bumpState 6699 u
  have ey : y = {s with choiceOcc := y.choiceOcc} :=
    choiceTrans (choiceTrans same eu) (show y = {u with choiceOcc := y.choiceOcc} from rfl)
  unfold access
  have desc := storeDescEntry (x.rn.toNat != 31)
  let seed := Mem.adDraw y
  let a := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
  let act := Mask.anyActive mask (width x)
  let bypass := fun d => transfer x mask d b init
  let fetch := fun d => Prog.peek (base x.rn) fun ptr =>
    readSized (zValue (zt x) vl) (transfer x mask d ptr)
  obtain ⟨z,ez,hd⟩ := desc (fun d => selectBase x.rn act (bypass d) (fetch d)) y
  rw [hd, show y.regs = s.regs from congrArg (·.regs) ey]
  have active : act = true := by
    cases h : act
    · exact (idle h).elim
    · rfl
  have pre := choiceTrans ey ez
  have zr : z.regs = s.regs := congrArg (·.regs) pre
  have select : selectBase x.rn act (bypass a) (fetch a) = spCheckProg (fetch a) := by
    simp [selectBase, active, sp]
  obtain ⟨v, same, cut⟩ := spEntry (fetch a) z
  rw [zr] at cut
  rcases cut with ⟨off, _⟩ | ⟨_, trap⟩
  · rw [bad] at off
    cases off
  · refine ⟨v, choiceTrans pre same, .inr ⟨sp, bad, ?_⟩⟩
    exact (congrArg (fun p : Prog => p.run z) select).trans trap

def activeWalk (a : Fields) (vl : Nat) (r : Regs) (seed : AccessDescriptor) : Prog :=
  let mask := pValue (pg a) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
  transfer a mask (accSVEV2 .MemOp_STORE false true (a.rn.toNat != 31) seed r)
    (base a.rn r) (zValue (zt a) vl r)

theorem activeCut (a : Fields) (vl : Nat) (s : State)
    (safe : a.rn.toNat ≠ 31 ∨ spBad s.regs = false) :
    ∃ (v : State) (seed : AccessDescriptor), v.regs = s.regs ∧ v.mem = s.mem ∧
      v.events = s.events ∧ (finish a vl).run s = (activeWalk a vl s.regs seed).run v :=
  transferCut a vl s _ rfl safe

end St1bBi
end IsaWitness.Std.SveV1
