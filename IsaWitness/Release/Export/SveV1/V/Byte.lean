/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte
public import IsaWitness.Release.Export.SveV1.V.Trap

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Exception
set_option autoImplicit false

theorem byteFaultEntry {vl : Nat} {u z : State}
    (fault : (∃ x, Ld1bBi.AbortTrace x vl u z) ∨ (∃ x, St1bBi.St1bBiFault x vl u z)) :
    ∃ va acc, SveAbortTrace va acc u.regs z := by
  rcases fault with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩ |
    ⟨_, _, _, _, vr, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩
  · exact ⟨_, _, trace⟩
  · rw [vr] at trace
    exact ⟨_, _, trace⟩

theorem byteBanks {vl : Nat} {u z : State}
    (fault : (∃ x, Ld1bBi.AbortTrace x vl u z) ∨ (∃ x, St1bBi.St1bBiFault x vl u z)) :
    z.regs.gpr = u.regs.gpr ∧ z.regs.SP_EL0 = u.regs.SP_EL0 :=
  trapBanks (.inr (byteFaultEntry fault))

end IsaWitness.Std.SveV1
