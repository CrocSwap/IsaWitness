/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleRetired
public import IsaWitness.Cycle.Interface.CycleStmt

/-!
# `Release.TwoRun.CycleHandler`: the instruction body's exception handler (C6 b2.4)

`execHandler_spair`: `userBody`'s handler `execHandler enc w e` (the same drawn `enc`, `w` and the
same error `e` in both runs: the body's pairing ends errors with equal exceptions) pairs with
itself. In AArch64 (`UsingAArch32` answers `false`) an `SEE` / `UNDEFINED` / `UNPREDICTABLE`
exception takes `AArch64_UndefinedFault` (`Exc.undefinedFault`, an exception entry: OPEN premise
`hexc`, the rule library's `Call.exc` pattern); a taken exception returns; any other is rethrown.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
set_option autoImplicit false

theorem execHandler_spair {er : Event → Event} {Se Se₂ S' : SLab}
    (enc : __InstrEnc) (w : BitVec 32) (e : exception)
    (hle : Se.Le Se₂) (hleS : Se.Le S')
    (ha64 : ∀ s, Se.sinv s → (UsingAArch32 () : SailM Bool) s = .ok false s)
    (hexc : SPairM er Se Se₂ S' Eq (AArch64_UndefinedFault () : SailM Unit)
      (AArch64_UndefinedFault ())) :
    SPairM er Se Se₂ S' Eq (execHandler enc w e) (execHandler enc w e) := by
  intro s s' hs
  unfold SPairAt execHandler
  by_cases hc : ((IsSEE e || IsUNDEFINED e) || IsUNPREDICTABLE e) = true
  · simp only [hc, ↓reduceIte, bind, EStateM.bind, ha64 s hs.2.1, ha64 s' hs.2.2,
      Bool.false_eq_true]
    exact hexc s s' hs
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : IsExceptionTaken e = true
    · simp only [ht, ↓reduceIte]
      exact ⟨rfl, SameObs.nil rfl rfl, hleS _ _ hs⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, SameObs.nil rfl rfl, hle _ _ hs⟩

end IsaWitness.Release.TwoRun
