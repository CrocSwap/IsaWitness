/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

@[expose] public section
namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- Extend the legacy projection without duplicating V/Z low bits. -/
structure UserRegsSve extends UserRegs where
  zhi : Fin 32 → BitVec 1920
  p : Fin 16 → BitVec 256
  ffr : BitVec 256

def UserRegsSve.zfull (u : UserRegsSve) (i : Fin 32) : BitVec 2048 :=
  BitVec.append (u.zhi i) (u.vlow i)

def projRegsSve (s : State) : UserRegsSve :=
  { projRegs s with
    zhi := fun i => s.regs._Z[i].extractLsb' 128 1920
    p := fun i => s.regs._P[i]
    ffr := s.regs._FFR }

structure SveViewFacts : Prop where
  legacy : ∀ s, (projRegsSve s).toUserRegs = projRegs s
  vector : ∀ s i, (projRegsSve s).zfull i = s.regs._Z[i]
  pred : ∀ s i, (projRegsSve s).p i = s.regs._P[i]
  firstFault : ∀ s, (projRegsSve s).ffr = s.regs._FFR

end IsaWitness.Std.UserView
