/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.Arch.Interface.Translate.View

/-! For two successfully translated low addresses with the same low 56 bits,
the data-read translations agree. If top-byte ignore is off, success forces
both addresses to be the same canonical address. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Translate
set_option autoImplicit false

/-- With top-byte ignore disabled, a successful low translation has a zero top byte. -/
theorem canonicalLow {c : Cfg} {m : PhysMem} {v : BitVec 64} {a : Access}
    {pa : Nat} {u : Option LeafUpdate} (bits : c.iaBits ≤ 56) (off : c.tbi = false)
    (low : v.getLsbD 55 = false) (h : okResult (translate c m a v) = some (pa,u)) :
    v.toNat < 2 ^ 56 := by
  have ok : c.vaOutOfRange a v = false := by
    apply Bool.eq_false_iff.mpr
    intro b
    simp [translate,b,okResult] at h
  have top : c.addrTop a = 63 := by simp [Cfg.addrTop,off]
  have nonempty : ¬ 63 < c.iaBits := by omega
  have z : field v.toNat 63 c.iaBits = 0 := by
    simp only [Cfg.vaOutOfRange,top,nonempty,↓reduceIte,upperHalf,low,Bool.false_eq_true] at ok
    simpa using ok
  unfold field at z
  rw [Nat.shiftRight_eq_div_pow] at z
  have bound : v.toNat / 2 ^ c.iaBits < 2 ^ (64 - c.iaBits) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact v.isLt
  rw [Nat.mod_eq_of_lt bound] at z
  have small := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c.iaBits)).mp
    (show v.toNat / 2 ^ c.iaBits < 1 by omega)
  rw [Nat.one_mul] at small
  exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) bits)

theorem lowTagRead [IsaWitness.ModelIface.ModelFacts.ForArch]
    {c : Cfg} {m : PhysMem} {v w : BitVec 64} {a b : Access}
    {p q : Nat} {u z : Option LeafUpdate} (bits : c.iaBits ≤ 56)
    (lv : v.getLsbD 55 = false) (lw : w.getLsbD 55 = false)
    (tag : v.toNat % 2^56 = w.toNat % 2^56)
    (x : okResult (translate c m a v) = some (p,u))
    (y : okResult (translate c m b w) = some (q,z)) :
    translate c m ⟨false,true,false,true⟩ w = translate c m ⟨false,true,false,true⟩ v := by
  cases tbi : c.tbi with
  | false =>
    rw [Nat.mod_eq_of_lt (canonicalLow bits tbi lv x),
      Nat.mod_eq_of_lt (canonicalLow bits tbi lw y)] at tag
    rw [BitVec.eq_of_toNat_eq tag]
  | true =>
    apply tagInsensitive' c m _ v w bits tbi (by simp)
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_setWidth] using tag

end IsaWitness.Std.Translate
end
