/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView.Defs

/-!
# `UserRegsSve`: the EL0 user registers with the SVE state (decision 264, statement)

`UserRegs` (Kit/UserView, v2.1 frozen) keeps only the low 128 bits of each vector register. IM v2.1 also needs
the SVE user state, so `UserRegsSve` extends `UserRegs` with:
- `zhi i`: the upper 1920 bits of `Z i`;
- `p i`: the predicate registers;
- `ffr`: the first-fault register.

The whole `Z i` is `zhi i ++ vlow i` (`UserRegsSve.zfull`), so the V/Z aliasing holds by construction: no field
duplicates the low 128 bits. `projRegsSve` reads the model state. Its `UserRegs` part is `projRegs`, and its
`zfull` is the model's `_Z` (proofs in `IsaWitness.Std.UserView.UserView.UserRegsSve`).
-/

@[expose] public section

namespace IsaWitness.Std.UserView

open ArmFull
open IsaWitness.Std (State)

set_option autoImplicit false

/-- `UserRegs` plus the SVE user state: the high part of every `Z` register, the predicate registers and `FFR`. -/
structure UserRegsSve extends UserRegs where
  zhi : Fin 32 → BitVec 1920   -- bits 2047..128 of Z0..Z31 (bits 127..0 are `vlow`)
  p   : Fin 16 → BitVec 256    -- P0..P15
  ffr : BitVec 256             -- FFR

/-- The whole `Z i` register: the high part above the `UserRegs` vector low part. -/
def UserRegsSve.zfull (u : UserRegsSve) (i : Fin 32) : BitVec 2048 :=
  BitVec.append (u.zhi i) (u.vlow i)

/-- The SVE user-register projection: `projRegs` plus the model's `_Z` high parts, `_P` and `_FFR`. -/
def projRegsSve (m : State) : UserRegsSve :=
  { projRegs m with
    zhi := fun i => (m.regs._Z[i]).extractLsb' 128 1920
    p   := fun i => m.regs._P[i]
    ffr := m.regs._FFR }

end IsaWitness.Std.UserView
