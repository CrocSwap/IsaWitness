/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Cut
public import IsaWitness.ModelIface.Step.Proof.SveV1.B.Mask

public section
namespace IsaWitness.Std.SveV1.Bytes
open Sail ArmFull ArmFull.Functions LdstKit Mem
set_option autoImplicit false

theorem loadDescEntry
    [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
    (tag : Bool) (k : AccessDescriptor → Prog) (s : State) :
    ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
      (accSVEProgV2 .MemOp_LOAD false true tag k).run s =
        (k (accSVEV2 .MemOp_LOAD false true tag (adDraw s) s.regs)).run u :=
  ⟨_,skipOnly (accVectorSites s.regs) (bumpState 769 s),
    pd.accASIMDProg_run .MemOp_LOAD false tag
      (fun d => k { d with acctype := .AccessType_SVE, contiguous := true }) s⟩

theorem loadIdle {p vl : Nat} (m : BitVec p) (zt : Fin 32) (a b : Int → BitVec 64)
    (d : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
    (empty : Mask.anyActive m 8 = false) :
    load m zt p a d data init = load m zt p b d data init := by
  have count : (fdiv_int p (fdiv_int 8 8)).toNat = p := by
    rw [show fdiv_int 8 8 = 1 by decide]
    simp [fdiv_int, show ¬ (p : Int) < 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg p)]
  have step (n i : Nat) (lim : i + n ≤ p) (v : BitVec 8 × BitVec vl) :
      walk (loadStep m a d) (fun x => writeZ zt x.2) n i v =
      walk (loadStep m b d) (fun x => writeZ zt x.2) n i v := by
    induction n generalizing i v with
    | zero => rfl
    | succ n ih =>
      have off := sve_inactive_mask m 8 empty i (by rw [count]; omega)
      simp only [walk, loadStep, off, Bool.false_eq_true, ite_false]
      exact ih _ (by omega) _
  exact step p 0 (by omega) _

end IsaWitness.Std.SveV1.Bytes
namespace IsaWitness.Std.SveV1.Ld1bBi
open Sail ArmFull ArmFull.Functions Bytes LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

theorem finishCut (x : Fields) (vl : Nat) (s : State) :
    let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    ∃ (v : State) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
      v = {s with choiceOcc := v.choiceOcc} ∧
      let d := accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs
      ((finish x vl).run s =
        (transfer x mask init data d (base x.rn s.regs)).run v ∨
        (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
          (finish x vl).run s = AArch64_SPAlignmentFault () v)) := by
  intro mask
  unfold finish
  rw [pr.run_choose]
  obtain ⟨b,hb⟩ : ∃ v, Undef.run (.bits 64) (nextLabel 6140 s) (bumpState 6140 s) =
      .ok v (bumpState 6140 s) := ⟨_,rfl⟩
  rw [hb]
  dsimp only
  generalize h : bumpState 6140 s = t
  have same : t = {s with choiceOcc := t.choiceOcc} := by rw [← h]; rfl
  let go := fun (m : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8)))
      (init : BitVec vl) (data : BitVec 8) =>
    (access x m init data b)
  obtain ⟨u,eu,eq⟩ := sizedEntry (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (fun m => .choose 6141 (.bits vl) fun init => .choose 6142 (.bits 8) (go m init)) t
  erw [eq, show t.regs = s.regs from congrArg (·.regs) same]
  obtain ⟨init,hi⟩ := bitsEntry 6141
    (fun i => .choose 6142 (.bits 8) (go mask i)) u
  obtain ⟨data,hd⟩ := bitsEntry 6142 (go mask init) (bumpState 6141 u)
  rw [hi, hd]
  let y := bumpState 6142 (bumpState 6141 u)
  unfold go
  let r := y
  have er : r = {s with choiceOcc := r.choiceOcc} :=
    choiceTrans (choiceTrans same eu) (show r = {u with choiceOcc := r.choiceOcc} from rfl)
  unfold access
  let seed := Mem.adDraw r
  let a := accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed s.regs
  let act := Mask.anyActive mask 8
  let idle := fun d => transfer x mask init data d b
  let fetch := fun d => Prog.peek (base x.rn) (transfer x mask init data d)
  obtain ⟨z,ez,hz⟩ := loadDescEntry (x.rn.toNat != 31)
    (fun d => selectBase x.rn act (idle d) (fetch d)) r
  erw [hz, show r.regs = s.regs from congrArg (·.regs) er]
  obtain ⟨v,ev,cut⟩ := selectEntry x.rn act (idle a) (fetch a) z
  have sameV := choiceTrans (choiceTrans er ez) ev
  have regs : v.regs = s.regs := congrArg (·.regs) sameV
  refine ⟨v,seed,init,data,sameV,?_⟩
  rcases cut with run | ⟨sp,bad,trap⟩
  · left
    rw [run]
    cases hm : act
    · simp only [Bool.false_eq_true, ite_false, idle, transfer]
      exact congrArg (fun p : Prog => p.run v) (loadIdle _ _ _ _ _ _ _ hm)
    · simp only [ite_true, fetch, pr.run_peek, regs, a]
  · rw [show z.regs = s.regs from congrArg (·.regs) (choiceTrans er ez)] at bad
    exact .inr ⟨sp,bad,trap⟩

end IsaWitness.Std.SveV1.Ld1bBi
namespace IsaWitness.Std.SveV1.Ld1bBr
open Sail ArmFull ArmFull.Functions Bytes LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

theorem finishCut (x : Fields) (vl : Nat) (s : State) :
    let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    ∃ (v : State) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
      v = {s with choiceOcc := v.choiceOcc} ∧
      let d := accSVEV2 .MemOp_LOAD false true true seed s.regs
      ((finish x vl).run s =
        (transfer x mask init data d (base x.rn s.regs, offset x.rm s.regs)).run v ∨
        (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
          (finish x vl).run s = AArch64_SPAlignmentFault () v)) := by
  intro mask
  unfold finish
  rw [pr.run_choose]
  obtain ⟨b,hb⟩ : ∃ v, Undef.run (.bits 64) (nextLabel 5923 s) (bumpState 5923 s) =
      .ok v (bumpState 5923 s) := ⟨_,rfl⟩
  rw [hb]
  dsimp only
  generalize h : bumpState 5923 s = t
  have same : t = {s with choiceOcc := t.choiceOcc} := by rw [← h]; rfl
  let go := fun (m : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8)))
      (init : BitVec vl) (data : BitVec 8) =>
    (Prog.choose 5926 (.bits 64) fun off => access x m init data b off)
  obtain ⟨u,eu,eq⟩ := sizedEntry (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (fun m => .choose 5924 (.bits vl) fun init => .choose 5925 (.bits 8) (go m init)) t
  erw [eq, show t.regs = s.regs from congrArg (·.regs) same]
  obtain ⟨init,hi⟩ := bitsEntry 5924
    (fun i => .choose 5925 (.bits 8) (go mask i)) u
  obtain ⟨data,hd⟩ := bitsEntry 5925 (go mask init) (bumpState 5924 u)
  rw [hi, hd]
  let y := bumpState 5925 (bumpState 5924 u)
  unfold go
  obtain ⟨off,ho⟩ := bitsEntry 5926 (access x mask init data b) y
  erw [ho]
  let r := bumpState 5926 y
  have er : r = {s with choiceOcc := r.choiceOcc} :=
    choiceTrans (choiceTrans same eu) (show r = {u with choiceOcc := r.choiceOcc} from rfl)
  unfold access
  let seed := Mem.adDraw r
  let a := accSVEV2 .MemOp_LOAD false true true seed s.regs
  let act := Mask.anyActive mask 8
  let idle := fun d => transfer x mask init data d (b,off)
  let fetch := fun d => Prog.peek (base x.rn) fun p =>
    .peek (offset x.rm) fun q => transfer x mask init data d (p,q)
  obtain ⟨z,ez,hz⟩ := loadDescEntry true
    (fun d => selectBase x.rn act (idle d) (fetch d)) r
  erw [hz, show r.regs = s.regs from congrArg (·.regs) er]
  obtain ⟨v,ev,cut⟩ := selectEntry x.rn act (idle a) (fetch a) z
  have sameV := choiceTrans (choiceTrans er ez) ev
  have regs : v.regs = s.regs := congrArg (·.regs) sameV
  refine ⟨v,seed,init,data,sameV,?_⟩
  rcases cut with run | ⟨sp,bad,trap⟩
  · left
    rw [run]
    cases hm : act
    · simp only [Bool.false_eq_true, ite_false, idle, transfer]
      exact congrArg (fun p : Prog => p.run v) (loadIdle _ _ _ _ _ _ _ hm)
    · simp only [ite_true, fetch, pr.run_peek, regs, a]
  · rw [show z.regs = s.regs from congrArg (·.regs) (choiceTrans er ez)] at bad
    exact .inr ⟨sp,bad,trap⟩

end IsaWitness.Std.SveV1.Ld1bBr
