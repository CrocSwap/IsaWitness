/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Cut

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Bytes LdstKit UserView
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

namespace Ld1bBi

def idleMask (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r) 8 = false

def zeroMask (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r = 0

def guarded (x : Fields) (vl : Nat) (r : Regs) : Prop :=
  idleMask x vl r ∨ (x.rn.toNat = 31 ∧ spBad r = true)

omit pr pa pl pd in
theorem emptyWalk {p vl : Nat} (m : BitVec p) (d : Fin 32) (a : Int → BitVec 64)
    (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
    (off : Mask.anyActive m 8 = false) :
    ∃ v : BitVec vl, load m d p a acc data init = writeZ d v := by
  have count : (fdiv_int p (fdiv_int 8 8)).toNat = p := by
    rw [show fdiv_int 8 8 = 1 by decide]
    simp [fdiv_int, show ¬ (p : Int) < 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg p)]
  have step (n i : Nat) (lim : i + n ≤ p) (v : BitVec 8 × BitVec vl) :
      ∃ z : BitVec vl, walk (loadStep m a acc) (fun x => writeZ d x.2) n i v = writeZ d z := by
    induction n generalizing i v with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      have h := sve_inactive_mask m 8 off i (by rw [count]; omega)
      simp only [walk, loadStep, h, Bool.false_eq_true, ite_false]
      exact ih _ (by omega) _
  exact step p 0 (by omega) _

theorem guardedCut (x : Fields) (vl : Nat) (s : State) (guard : guarded x vl s.regs) :
    ∃ u, u = {s with choiceOcc := u.choiceOcc} ∧
      ((∃ v : BitVec vl, (finish x vl).run s = (writeZ (zt x) v).run u) ∨
        (x.rn.toNat = 31 ∧ spBad s.regs = true ∧
          (finish x vl).run s = AArch64_SPAlignmentFault () u)) := by
  by_cases off : idleMask x vl s.regs
  · obtain ⟨u, seed, init, data, same, cut⟩ := finishCut x vl s
    refine ⟨u, same, ?_⟩
    rcases cut with run | fault
    · left
      rw [run, transfer]
      exact Exists.imp (fun v eq => congrArg (fun p : Prog => p.run u) eq)
        (emptyWalk _ _ _ _ _ _ off)
    · exact .inr fault
  obtain ⟨sp, bad⟩ := guard.resolve_left off
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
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

  have active : act = true := by
    cases h : act
    · exact (off h).elim
    · rfl
  have pre := choiceTrans er ez
  have zr : z.regs = s.regs := congrArg (·.regs) pre
  have select : selectBase x.rn act (idle a) (fetch a) = spCheckProg (fetch a) := by
    simp [selectBase, active, sp]
  obtain ⟨v, same, cut⟩ := spEntry (fetch a) z
  rw [zr] at cut
  rcases cut with ⟨ok, _⟩ | ⟨_, trap⟩
  · rw [bad] at ok
    cases ok
  · refine ⟨v, choiceTrans pre same, .inr ⟨sp, bad, ?_⟩⟩
    exact (congrArg (fun p : Prog => p.run z) select).trans trap

end Ld1bBi
end IsaWitness.Std.SveV1
