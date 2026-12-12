/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.ReservedHit
public import IsaWitness.Std.Cycle.RegistryV2.Model.ReservedAction
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem reserved (pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_Reserved pc w s =
      if reservedHit w (Register.SEE.get s.regs) then reservedAction w s else terminal s := by
  let tag := w.extractLsb' 16 16 == 0#16
  let below := Register.SEE.get s.regs <b 1017
  change (do
      let b ← (if tag then (do let n ← readReg Register.SEE; pure (n <b 1017)) else pure false)
      if b then reservedAction w else terminal : SailM Unit) s =
    if (tag && below) then reservedAction w s else terminal s
  cases h : tag <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
  · rfl
  · change (if below then reservedAction w else terminal) s = _
    cases below <;> rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
