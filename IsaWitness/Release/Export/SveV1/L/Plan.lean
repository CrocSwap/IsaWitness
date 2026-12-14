/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Forms.Export.SveV1.B.Cut
public import IsaWitness.ModelIface.Step.Export.SveV1.B
public import IsaWitness.ModelIface.Step.Export.SveV1.L

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1
open Bytes SimdLength LdstKit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def LoadRun (p : BytePlan) (zt : Fin 32) (acc : AccessDescriptor)
    (s : State) (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  let call := fun i => Mem_read (p.va i) 1 acc
  let pass := fun i u v => ∃ b, call i u = .ok b v
  (∃ (u : State) (z : BitVec p.vlBits),
    ByteFold pass (fun _ _ _ => False) p.lanes s u p.lanes none ∧
    (∀ i < p.vlBits / 8, i ∉ p.lanes → z.extractLsb' (8 * i) 8 = 0#8) ∧
    res = (writeZ zt z).run u) ∨
    ∃ done i rest u e t, p.lanes = done ++ i :: rest ∧
      ByteFold pass (fun _ _ _ => False) done s u done none ∧
      call i u = .error e t ∧ res = .error e t

variable [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem loadRunPlan (s u : State) (w : BitVec 32) (imm : Bool) (acc : AccessDescriptor)
    (addr : Int → BitVec 64) (va : ∀ i : Nat, addr i = (planOf s w false imm).va i)
    (data : BitVec 8) (init : BitVec (lengthAt s.regs).toNat) :
    let p := planOf s w false imm
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
    let pg : Fin 16 := ⟨(w.extractLsb' 10 3).toNat,
      Nat.lt_trans (w.extractLsb' 10 3).isLt (of_decide_eq_true rfl)⟩
    let m := pValue pg n s.regs
    let zt := (w.extractLsb' 0 5).toFin
    LoadRun p zt acc u ((load m zt n addr acc data init).run u) := by
  intro p n pg m zt
  have ids : ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) = p.lanes :=
    loadPlanLanes s w imm
  have hn : n = (lengthAt s.regs).toNat / 8 := storeCheckedDiv _ 8
  have h := loadZeroFold m zt addr acc n 0 (by omega) (data,init) u (by simp)
  dsimp only at h
  rw [ids] at h
  rcases h with ⟨t, v, fold, zero, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · refine .inl ⟨t, v, fold.mapCalls ?_ (fun _ _ _ _ h => h), ?_, ok⟩
    · intro j _ x y h
      rw [va] at h
      exact h
    · intro i hi inactive
      change i < (lengthAt s.regs).toNat / 8 at hi
      rw [← ids, List.mem_filter] at inactive
      apply zero i (by omega)
      exact Bool.eq_false_iff.mpr fun active =>
        inactive ⟨List.mem_range'.mpr ⟨by omega, by omega⟩, active⟩
  · obtain ⟨rest, eq⟩ : ∃ rest, p.lanes = done ++ i :: rest := fold.cut
    obtain ⟨v, pre, last⟩ := fold.beforeFault
    change Mem_read (addr i) 1 acc v = .error e t at last
    rw [va] at last
    refine .inr ⟨done, i, rest, v, e, t, eq, pre.mapCalls ?_ (fun _ _ _ _ h => h), last, bad⟩
    intro j _ x y h
    rw [va] at h
    exact h

end IsaWitness.Std.SveV1
