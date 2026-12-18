/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Val
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM0
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM32
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Flags`: the Local trace's flag facts (D2309 C3)

The conditions at the `b.cond` words from the flags (`hi_false_of_flags`, `ne_false_of_flags`,
`eq_false_of_flags`), and the flags of the 32-bit compares: `cmp w9, #0x3c` with `W9 ≤ 0x3c`
leaves `HI` false (`cmpW9_hi`, over the 61 values), `subs w8, w9, #1` with `W9 ≥ 2` leaves
`Z = 0` (`subsW8_z`, over `KitL1BitsM.awc32_snd`) and writes `W9 - 1` (`subsW8_val`). With the
trajectory GPRs they read (`Ent.gK_r`).
-/
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 100000

theorem hi_false_of_flags (p : ProcState) (h : p.C = 0#1 ∨ p.Z = 1#1) :
    Forms.Conditional.holds 8#4 p = false := by
  rw [KitL1.holds_nzcv]
  rcases h with h | h
  · rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.Z with hz | hz <;>
      rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hz, h, hv] <;> decide
  · rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
      rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, h, hc, hv] <;> decide

theorem ne_false_of_flags (p : ProcState) (h : p.Z = 1#1) :
    Forms.Conditional.holds 1#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

theorem eq_false_of_flags (p : ProcState) (h : p.Z = 0#1) :
    Forms.Conditional.holds 0#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `cmp w9, #0x3c`'s flags, from `W9`. -/
theorem cmpW9_flags (u : UserRegs) :
    (KitL1.addSubImmU true cmpW9 u).2 =
      (AddWithCarry ((u.gpr 9).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 0x3c#12 0#1))
        (Forms.AddSubImm.cin true)).2 := by
  rfl

private theorem cmpW9_hi_fin : ∀ n : Fin 61,
    Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 0x3c#12 0#1))
        (Forms.AddSubImm.cin true)).2 1 1 = 0#1 ∨
      Sail.BitVec.extractLsb (AddWithCarry (BitVec.ofNat 32 n)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 0x3c#12 0#1))
        (Forms.AddSubImm.cin true)).2 2 2 = 1#1 := by
  decide +kernel

/-- `cmp w9, #0x3c` with `W9 ≤ 0x3c`: `C = 0` or `Z = 1` (`HI` false). -/
theorem cmpW9_hi (u : UserRegs) (y : BitVec 32) (h : u.gpr 9 = y.setWidth 64)
    (hy : y.toNat ≤ 0x3c) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true cmpW9 u).2 1 1 = 0#1 ∨
      Sail.BitVec.extractLsb (KitL1.addSubImmU true cmpW9 u).2 2 2 = 1#1 := by
  rw [cmpW9_flags, h]
  have hy' : (y.setWidth 64).setWidth 32 = BitVec.ofNat 32 (⟨y.toNat, by omega⟩ : Fin 61) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hy']
  exact cmpW9_hi_fin _

/-- `subs w8, w9, #1`'s value: `W9 - 1`, zero-extended. -/
theorem subsW8_val (u : UserRegs) :
    (KitL1.addSubImmU true subsW8 u).1 = ((u.gpr 9).setWidth 32 - 1#32).setWidth 64 := by
  rw [KitL1.addSubImmU_val32 _ _ _ (by decide)]
  rw [IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  rfl

/-- `subs w8, w9, #1` with `W9 ≥ 2`: `Z = 0`. -/
theorem subsW8_z (u : UserRegs) (h : 2 ≤ ((u.gpr 9).setWidth 32).toNat) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true subsW8 u).2 2 2 = 0#1 := by
  have e1 : (KitL1.addSubImmU true subsW8 u).2 =
      (AddWithCarry ((u.gpr 9).setWidth 32)
        (Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 1#12 0#1))
        (Forms.AddSubImm.cin true)).2 := rfl
  rw [e1, IsaWitness.ModelIface.KitL1BitsM.awc32_snd, Push.flag_z,
    IsaWitness.ModelIface.KitL1BitsM.zbit32]
  generalize (u.gpr 9).setWidth 32 = x at h ⊢
  have hs : x + Forms.AddSubImm.opnd2 true (Forms.AddSubImm.immOf32 1#12 0#1) +
      (Forms.AddSubImm.cin true).setWidth 32 = x - 1#32 := by
    simp only [Forms.AddSubImm.opnd2, Forms.AddSubImm.cin, ↓reduceIte]
    have : Forms.AddSubImm.immOf32 1#12 0#1 = 1#32 := by decide +kernel
    rw [this]
    bv_omega
  rw [hs]
  have hne : (x - 1#32 == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_sub] at this
    simp at this
    omega
  rw [hne]
  rfl

namespace Ent
variable (e : Ent)

theorem g6_8 : (e.gAt 6)[8] = e.rc.setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g12_9 : (e.gAt 12)[9] = (e.hi >>> 26).setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g29_8 : (e.gAt 29)[8] = e.own := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g29_9 : (e.gAt 29)[9] = e.tls := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g35_9 : (e.gAt 35)[9] = e.used.setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

/-- The flag-only steps leave the GPRs (stated over a variable file: `rfl` on the trajectory
itself unfolds it). -/
theorem stepG_6 (g : Vector (BitVec 64) 31) : e.stepG 6 g = g := rfl
theorem stepG_12 (g : Vector (BitVec 64) 31) : e.stepG 12 g = g := rfl
theorem stepG_29 (g : Vector (BitVec 64) 31) : e.stepG 29 g = g := rfl

end Ent
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
