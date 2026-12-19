/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv

public section
namespace IsaWitness.Release.TwoRun.PairReadScopeAF
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- `x` and `y` agree on every bit but 10 (AF). -/
@[expose] def Bits10 (x y : Nat) : Prop := ∀ k, k ≠ 10 → x.testBit k = y.testBit k

/-- `t` is `s` with access flags set: the same registers; every aligned descriptor equal up to
bit 10, with AF never cleared; every present byte kept; every changed descriptor fully present. -/
@[expose] def AFStep (ee : Bool) (s t : State) : Prop :=
  t.regs = s.regs ∧
  (∀ a, a % 8 = 0 → Bits10 (readDesc (memOf t) ee a).toNat (readDesc (memOf s) ee a).toNat ∧
    ((readDesc (memOf s) ee a).toNat.testBit 10 = true →
      (readDesc (memOf t) ee a).toNat.testBit 10 = true)) ∧
  (∀ x, (s.mem.get? x).isSome = true → (t.mem.get? x).isSome = true) ∧
  (∀ a, a % 8 = 0 → readDesc (memOf t) ee a = readDesc (memOf s) ee a ∨
    ∀ j < 8, (t.mem.get? (a + j)).isSome = true)

end IsaWitness.Release.TwoRun.PairReadScopeAF
