/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinJoin

/-! Places for the tables and the pages of a finite list: one after the other above 4 GiB, away from the start table.
The devices of the model are below 4 GiB. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Entry.Interrupted.TwinPlan
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate TwinWalk TwinKeys
set_option autoImplicit false

variable {c : Cfg} {ps : List Nat} {A kind : Nat} {w x gp : Nat → Bool}

theorem inside {a : Nat} (h : a < 2 ^ c.oaBits) : c.oaOutOfRange a = false := by
  simp [Cfg.oaOutOfRange, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem no_device {a : Nat} (h : 2 ^ 32 ≤ a) : isMMIO a = false := by
  have e1 : ArmFull.Functions.GIC_BASE.toNat = 11264 := by decide
  have e2 : ArmFull.Functions.UART_BASE.toNat = 15360 := by decide
  simp only [isMMIO, e1, e2, Nat.shiftRight_eq_div_pow, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem slots_granule {σ : Nat} (h : σ < 2 ^ stride c.tgx) : 8 * σ + 8 ≤ 2 ^ granuleBits c.tgx := by
  cases e : c.tgx <;> simp only [e, stride, granuleBits] at h ⊢ <;> omega

theorem granule_split (c : Cfg) : ∃ q, 2 ^ granuleBits c.tgx = 4096 * q := Nat.pow_dvd_pow 2 (granule_ge (c := c))

end IsaWitness.Release.Export.Entry.Interrupted.TwinPlan
end
