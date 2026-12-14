/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.B.Fold

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false

private theorem putCast {w : Nat} (v : BitVec 8) (h : w = 8) (i : Nat) :
    (Sail.BitVec.castWidth (m := w) v).getLsbD i = v.getLsbD i := by
  subst w
  rw [Sail.BitVec.castWidth_eq]

theorem loadPutByte {n : Nat} (x : BitVec n) (v : BitVec 8) (i j : Nat)
    (hj : 8 * j + 8 ≤ n) :
    (Fill.put i v x).extractLsb' (8 * j) 8 =
      if j = i then v else x.extractLsb' (8 * j) 8 := by
  have top : Sail.Int.toNatChecked ((((i : Int) +i 1) *i (8 : Nat)) -i 1) = 8 * i + 7 := by
    change Sail.Int.toNatChecked (((i : Int) + 1) * 8 - 1) = _
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  have lo : Sail.Int.toNatChecked ((i : Int) *i (8 : Nat)) = 8 * i := by
    change Sail.Int.toNatChecked ((i : Int) * 8) = _
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  unfold Fill.put
  rw [Sail.BitVec.castWidth_eq]
  generalize ht : Sail.Int.toNatChecked ((((i : Int) +i 1) *i (8 : Nat)) -i 1) = t
  generalize hl : Sail.Int.toNatChecked ((i : Int) *i (8 : Nat)) = l
  have tval := ht.symm.trans top
  have lval := hl.symm.trans lo
  have width : t - l + 1 = 8 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hkw : 8 * j + k < n := by omega
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, putCast v width, hkw, hk, decide_true, Bool.true_and]
  split
  · subst j
    simp [width, show ¬ 8 * i + k < l by omega, show 8 * i + k - l = k by omega, hk,
      show k < n by omega]
  · rename_i ne
    by_cases h : 8 * j + k < l
    · simp [h, hk]
    · have gap : 8 ≤ 8 * j + k - l := by omega
      simp [h, hk, width, Nat.not_lt.mpr gap, BitVec.getLsbD_of_ge v _ gap]


variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem loadZeroFold {p vl : Nat} (mask : BitVec p) (zt : Fin 32)
    (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (n i : Nat) (lim : 8 * (i + n) ≤ vl) (b : BitVec 8 × BitVec vl) (s : State)
    (prev : ∀ j < i, Mask.active mask 8 j = false → b.2.extractLsb' (8 * j) 8 = 0#8) :
    let ids := (List.range' i n).filter fun k : Nat => Mask.active mask 8 k
    let call := fun k : Nat => Mem_read (addr k) 1 acc
    let pass := fun k u t => ∃ v, call k u = .ok v t
    let run := (walk (loadStep mask addr acc) (fun x => writeZ zt x.2) n i b).run s
    (∃ (u : State) (v : BitVec vl), ByteFold pass (fun _ _ _ => False) ids s u ids none ∧
      (∀ j < i + n, Mask.active mask 8 j = false → v.extractLsb' (8 * j) 8 = 0#8) ∧
      run = (writeZ zt v).run u) ∨
    ∃ done k e t, ByteFold pass (fun j x y => call j x = .error e y) ids s t done (some k) ∧
      run = .error e t := by
  dsimp only
  induction n generalizing i b s with
  | zero => exact .inl ⟨s, b.2, .done _, prev, rfl⟩
  | succ n ih =>
    have advance (v : BitVec 8) (off : Mask.active mask 8 i = false → v = 0#8) :
        ∀ j < i + 1, Mask.active mask 8 j = false →
          (Fill.put i v b.2).extractLsb' (8 * j) 8 = 0#8 := by
      intro j hj h
      rw [loadPutByte _ _ _ _ (by omega)]
      split
      · subst j; exact off h
      · exact prev j (by omega) h
    rw [walk, loadStep, List.range', List.filter_cons]
    cases active : Mask.active mask 8 i
    · simp only [Bool.false_eq_true, ite_false]
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact ih (i+1) (by omega) (b.1, Fill.put i 0#8 b.2) s (advance _ (fun _ => rfl))
    · simp only [ite_true, hProg.run_call, Call.run, Mem.Call.run]
      cases step : Mem_read (addr i) 1 acc s with
      | error e t => exact .inr ⟨[], i, e, t, .stop step, rfl⟩
      | ok v u =>
        rcases ih (i+1) (by omega) (v, Fill.put i v b.2) u
            (advance v (by rw [active]; simp)) with ⟨t, z, fold, keepZ, run⟩ | ⟨ds,j,e,t,fold,run⟩
        · rw [show i + (n + 1) = i + 1 + n by omega]
          exact .inl ⟨t, z, .next ⟨v,step⟩ fold, keepZ, run⟩
        · exact .inr ⟨i::ds,j,e,t,.next ⟨v,step⟩ fold,run⟩

end IsaWitness.Std.SveV1.Bytes
