/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Cut
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Inactive

public section
namespace IsaWitness.Std.SveV1.St1bBr
open Sail ArmFull ArmFull.Functions Bytes LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

theorem finishCut (x : Fields) (vl : Nat) (s : State) :
    let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    ∃ (v : State) (seed : AccessDescriptor), v = {s with choiceOcc := v.choiceOcc} ∧
      let d := accSVEV2 .MemOp_STORE false true true seed s.regs
      ((finish x vl).run s =
        (transfer x mask d (base x.rn s.regs, offset x.rm s.regs) (zValue (zt x) vl s.regs)).run v ∨
        (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
          (finish x vl).run s = AArch64_SPAlignmentFault () v)) := by
  intro mask
  unfold finish
  rw [pr.run_choose]
  obtain ⟨b,hb⟩ : ∃ v, Undef.run (.bits 64) (nextLabel 6550 s) (bumpState 6550 s) =
      .ok v (bumpState 6550 s) := ⟨_,rfl⟩
  rw [hb]
  dsimp only
  generalize h : bumpState 6550 s = t
  have same : t = {s with choiceOcc := t.choiceOcc} := by rw [← h]; rfl
  obtain ⟨u,eu,eq⟩ := sizedEntry (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (fun m => .choose 6551 (.bits 64) fun off => .choose 6552 (.bits vl) fun init =>
        access x m init b off) t
  rw [eq, show t.regs = s.regs from congrArg (·.regs) same]
  obtain ⟨off,ho⟩ := bitsEntry 6551
    (fun o => .choose 6552 (.bits vl) fun init => access x mask init b o) u
  rw [ho]
  obtain ⟨init,hi⟩ := bitsEntry 6552 (access x mask · b off) (bumpState 6551 u)
  rw [hi]
  let y := bumpState 6552 (bumpState 6551 u)
  have ey : y = {s with choiceOcc := y.choiceOcc} :=
    choiceTrans (choiceTrans same eu) (show y = {u with choiceOcc := y.choiceOcc} from rfl)
  unfold access
  have desc := storeDescEntry true
  let seed := Mem.adDraw y
  let a := accSVEV2 .MemOp_STORE false true true seed s.regs
  let act := Mask.anyActive mask (width x)
  let idle := fun d => transfer x mask d (b,off) init
  let fetch := fun d => Prog.peek (base x.rn) fun ptr =>
    Prog.peek (offset x.rm) fun idx => readSized (zValue (zt x) vl) (transfer x mask d (ptr,idx))
  obtain ⟨z,ez,hd⟩ := desc (fun d => selectBase x.rn act (idle d) (fetch d)) y
  rw [hd, show y.regs = s.regs from congrArg (·.regs) ey]
  obtain ⟨v,ev,cut⟩ := selectEntry x.rn act (idle a) (fetch a) z
  have sameV := choiceTrans (choiceTrans ey ez) ev
  have regs : v.regs = s.regs := congrArg (·.regs) sameV
  rcases cut with run | ⟨sp,bad,trap⟩
  · rw [run]
    cases hm : act
    · refine ⟨v,seed,sameV,.inl ?_⟩
      have valid : width x ∈ [8,16,32,64] :=
        (by decide : ∀ q : BitVec 2,
          Sail.Int.toNatChecked (Int.shiftl 8 q.toNat) ∈ [8,16,32,64]) x.size
      simp only [Bool.false_eq_true, ite_false, idle, transfer, lanes,
        sve_inactive_store _ _ _ _ _ valid hm]
    · simp only [ite_true, fetch, pr.run_peek, regs]
      obtain ⟨q,hq,runq⟩ := sizedEntry (zValue (zt x) vl) (transfer x mask a (base x.rn
          s.regs, offset x.rm s.regs)) v
      rw [regs] at runq
      exact ⟨q,seed,choiceTrans sameV hq,.inl runq⟩
  · rw [show z.regs = s.regs from congrArg (·.regs) (choiceTrans ey ez)] at bad
    exact ⟨v,seed,sameV,.inr ⟨sp,bad,trap⟩⟩

theorem transferCut (x : Fields) (vl : Nat) (s : State)
    (mask : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (read : pValue (pg x) _ s.regs = mask)
    (safe : x.rn.toNat ≠ 31 ∨ spBad s.regs = false) :
    ∃ (v : State) (seed : AccessDescriptor), v.regs = s.regs ∧ v.mem = s.mem ∧
      v.events = s.events ∧ (finish x vl).run s =
        (store mask (zValue (zt x) vl s.regs) (width x) (lanes x vl)
          (address (base x.rn s.regs, offset x.rm s.regs))
          (accSVEV2 .MemOp_STORE false true true seed s.regs)).run v := by
  subst mask
  obtain ⟨v,seed,same,cut⟩ := finishCut x vl s
  refine ⟨v,seed,congrArg (·.regs) same,congrArg (·.mem) same,congrArg (·.events) same,?_⟩
  rcases cut with h | ⟨sp,bad,_⟩
  · exact h
  · simp [sp,bad] at safe

end IsaWitness.Std.SveV1.St1bBr
