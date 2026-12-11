/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Primitives.Defs
import all IsaWitness.Std.Forms.ScalarFP.Primitives.Defs
public import IsaWitness.Std.Forms.ScalarFP.Effects

@[expose] public section

/-! Scalar FP encodings and interpretation of the model's rounding and alternate-FP controls. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

theorem zero_run (f : Format) (sign : BitVec 1) (s : State) :
    FPZero sign f.bits s = .ok (zero f sign) s := by
  cases f <;> rfl

theorem infinity_run (f : Format) (sign : BitVec 1) (s : State) :
    FPInfinity sign f.bits s = .ok (infinity f sign) s := by
  cases f <;> rfl

theorem maxNormal_run (f : Format) (sign : BitVec 1) (s : State) :
    FPMaxNormal sign f.bits s = .ok (maxNormal f sign) s := by
  cases f <;> rfl

theorem rounding_run (fpcr : BitVec 64) (s : State) :
    FPRoundingMode fpcr s = .ok (rounding fpcr) s := by
  unfold FPRoundingMode rounding
  rcases format_cases (_get_FPCRType_RMode fpcr) with h | h | h | h <;> rw [h] <;> rfl

theorem defaultNaN_sail (f : Format) (fpcr : BitVec 64) :
    (defaultNaN f fpcr).sail = FPDefaultNaN__1 fpcr f.bits := by
  cases f <;>
    simp (config := {decide := true}) only [FPDefaultNaN__1, defaultNaN, Effects.sail_bind_effect,
      Effects.sail_pure, Effects.sail_alternateFP, Effects.alternateModel, Format.bits,
      ArmFull.assert, PreSail.assert] <;> rfl

end IsaWitness.Std.Forms.ScalarFP
