/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Forms.Export.SveV1.B.Cut
public import IsaWitness.ModelIface.Step.Export.SveV1.B
public import IsaWitness.ModelIface.Step.Export.SveV1.S
public import IsaWitness.UserView.Export.SveV1.V

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1
open Bytes SimdLength
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def StoreRun (p : BytePlan) (src : Nat → BitVec 8) (acc : AccessDescriptor)
    (s : State) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  let call := fun i => Mem_set (p.va i) 1 acc (src i)
  let pass := fun i u v => ∃ b, call i u = .ok b v
  (∃ t, ByteFold pass (fun _ _ _ => False) p.lanes s t p.lanes none ∧ res = .ok () t) ∨
    ∃ done i rest u e t, p.lanes = done ++ i :: rest ∧
      ByteFold pass (fun _ _ _ => False) done s u done none ∧
      call i u = .error e t ∧ res = .error e t

variable [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem storeRunPlan (s u : State) (w : BitVec 32) (imm : Bool) (acc : AccessDescriptor)
    (addr : Int → BitVec 64) (va : ∀ i : Nat, addr i = (planOf s w true imm).va i) :
    let p := planOf s w true imm
    let vl := (lengthAt s.regs).toNat
    let width := Sail.Int.toNatChecked (Int.shiftl 8 (w.extractLsb' 21 2).toNat)
    let pg : Fin 16 := ⟨(w.extractLsb' 10 3).toNat,
      Nat.lt_trans (w.extractLsb' 10 3).isLt (of_decide_eq_true rfl)⟩
    let m := pValue pg (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let n := Sail.Int.toNatChecked (Int.ediv vl width)
    let z := zValue (w.extractLsb' 0 5).toFin vl s.regs
    StoreRun p (sourceByte s w p) acc u ((store m z width n addr acc).run u) := by
  intro p vl width pg m n z
  have ids : ((List.range' 0 n).filter fun i : Nat => Mask.active m width i) = p.lanes :=
    storePlanLanes s w imm
  have src (i : Nat) (hi : i ∈ p.lanes) : lowByte z width i = sourceByte s w p i := by
    rw [show width = 8 * p.stride from storeWidth _]
    exact storePlanSource UserView.sveViewFacts s w imm i hi
  have h := storeFold m z width n addr acc u
  dsimp only at h
  rw [ids] at h
  rcases h with ⟨t, fold, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · refine .inl ⟨t, fold.mapCalls ?_ (fun _ _ _ _ h => h), ok⟩
    intro j hj x y h
    rw [va, src j hj] at h
    exact h
  · obtain ⟨rest, eq⟩ : ∃ rest, p.lanes = done ++ i :: rest := fold.cut
    obtain ⟨v, pre, last⟩ := fold.beforeFault
    have hi : i ∈ p.lanes := by rw [eq]; simp
    change Mem_set (addr i) 1 acc (lowByte z width i) v = .error e t at last
    rw [va, src i hi] at last
    refine .inr ⟨done, i, rest, v, e, t, eq, pre.mapCalls ?_ (fun _ _ _ _ h => h), last, bad⟩
    intro j hj x y h
    rw [va, src j (by rw [eq]; exact List.mem_append_left _ hj)] at h
    exact h

end IsaWitness.Std.SveV1
