/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr

/-! The leaf base and the preserved offset both fit the physical address
width. This includes successful alternatives carrying a leaf update. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Translate
set_option autoImplicit false

private theorem baseLow (d size : Nat) : field d 47 size <<< size < 2 ^ 56 := by
  unfold field
  by_cases h : size ≤ 48
  · rw [Nat.shiftLeft_eq]
    have x := Nat.mul_lt_mul_of_pos_right
      (Nat.mod_lt (d >>> size) (Nat.two_pow_pos (48 - size))) (Nat.two_pow_pos size)
    rw [← Nat.pow_add,Nat.sub_add_cancel h] at x
    exact Nat.lt_trans x (by decide)
  · simp [Nat.mod_one,Nat.shiftLeft_eq,Nat.sub_eq_zero_of_le (show 48 ≤ size by omega)]

private theorem baseBound (c : Cfg) (l d : Nat) : c.leafBase l d < 2 ^ 56 := by
  unfold Cfg.leafBase
  dsimp only
  split
  · apply Nat.or_lt_two_pow (baseLow _ _)
    unfold field
    rw [Nat.shiftLeft_eq]
    have := Nat.mod_lt (d >>> 12) (Nat.two_pow_pos 4)
    omega
  · exact baseLow _ _

theorem successBound [IsaWitness.ModelIface.ModelFacts.ForArch]
    {c : Cfg} {m : PhysMem} {a : Access} {v : BitVec 64} {alt : Alt}
    {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (chosen : alt ∈ (translate c m a v).alts) (ok : alt.outcome = .ok pa attrs ng gp) :
    pa < 2 ^ 56 := by
  obtain ⟨_,l,p,d,t,_,walk,rfl⟩ := ok_alt_src chosen ok
  have hl := walkFrom_leaf_level c m v 4 _ _ _ l p d t (by rw [walk])
  have bits := leaf_msb_le c l d.toNat (leafLevel_pos c l hl)
  unfold okAltOf at ok
  cases ok
  unfold Cfg.outputAddr
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (baseBound _ _ _)
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) bits)

end IsaWitness.Std.Translate
end
