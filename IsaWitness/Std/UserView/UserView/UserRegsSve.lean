/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.UserView.UserRegsSveDefs

/-! # `UserRegsSve` (decision 264, proofs): `projRegsSve` extends `projRegs` and reads `Z` whole -/

public section

namespace IsaWitness.Std.UserView

open ArmFull
open IsaWitness.Std (State)

set_option autoImplicit false

/-- The `UserRegs` part of `projRegsSve` is `projRegs`. -/
theorem projRegsSve_toUserRegs (m : State) : (projRegsSve m).toUserRegs = projRegs m := rfl

/-- A bit vector is its high part above its low part. -/
private theorem extract_append_extract {a b : Nat} (x : BitVec (a + b)) :
    BitVec.append (x.extractLsb' b a) (x.extractLsb' 0 b) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  by_cases h : j < b
  · simp [h]
  · have e : b + (j - b) = j := by omega
    have e2 : j - b < a := by omega
    simp [h, e, e2]

/-- `zhi ++ vlow` is the model's whole `Z` register (V/Z aliasing). -/
theorem projRegsSve_zfull (m : State) (i : Fin 32) : (projRegsSve m).zfull i = m.regs._Z[i] :=
  extract_append_extract (a := 1920) (b := 128) m.regs._Z[i]

/-- The vector low part read through `zfull`. -/
theorem projRegsSve_vlow (m : State) (i : Fin 32) :
    (projRegsSve m).vlow i = (m.regs._Z[i]).extractLsb' 0 128 := rfl

/-- The predicate registers and `FFR` are the model's. -/
theorem projRegsSve_p (m : State) (i : Fin 16) : (projRegsSve m).p i = m.regs._P[i] := rfl

theorem projRegsSve_ffr (m : State) : (projRegsSve m).ffr = m.regs._FFR := rfl

end IsaWitness.Std.UserView
