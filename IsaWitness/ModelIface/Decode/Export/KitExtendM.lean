/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit

/-!
# `ModelIface.Decode.Export.KitExtendM`: the `UXTX`/`LSL` register offset (D2458)

For the register-offset loads of `Release.TwoRun.CalleeSummary` (C3 `DecRef` steps 24/25, through
`Step.LdrRegKit.regOff`; C9: a Release module cannot unfold the model's extend):

* `regValue_uxtx`: `LoadStoreRegKit.regValue .ExtendType_UXTX sh v = v <<< sh` for a 64-bit `v`
  and `sh ≤ 4` (`Forms.AddSubExtend.regValue` is the same definition: equal by `rfl`).
-/

@[expose] public section
namespace IsaWitness.ModelIface.Decode.Export.KitExtendM
open IsaWitness.ModelIface.Decode.FormsStep
set_option autoImplicit false

theorem regValue_uxtx (sh : Nat) (hsh : sh ≤ 4) (v : BitVec 64) :
    LoadStoreRegKit.regValue .ExtendType_UXTX sh v = v <<< sh := by
  rcases (by omega : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
  · simp only [LoadStoreRegKit.regValue, LoadStoreRegKit.unsigned, LoadStoreRegKit.seed,
      ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_append]
    simp (config := { decide := true }) [Sail.BitVec.extractLsb, Sail.Int.toNatChecked,
      ArmFull.Functions.Zeros, Int.min_def, LoadStoreRegKit.hiIndex, LoadStoreRegKit.widthOf,
      BitVec.toNat_shiftLeft, BitVec.extractLsb_toNat, Nat.shiftLeft_eq]
    omega

end IsaWitness.ModelIface.Decode.Export.KitExtendM
