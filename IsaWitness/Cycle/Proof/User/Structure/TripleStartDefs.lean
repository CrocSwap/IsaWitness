/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.UserView ArmFull
namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

/-- Write `v : BitVec 128` into the low 128 bits of vector register `i`, zero-extending to 2048. -/
def setVLow (i : Fin 32) (v : BitVec 128) (r : Regs) : Regs :=
  SimdReg.updateZ i (BitVec.zeroExtend 2048 v) r

/-- Parameterized LD3 start state with arbitrary low 128-bit values `(v0, v1)` in `V0` and `V1`. -/
def tripleStart (base : State) (v0 v1 : BitVec 128) : State :=
  { base with regs := setVLow 1 v1 (setVLow 0 v0 base.regs) }

/-- Varying only the low 64-bit lanes `(lo0, lo1) : BitVec 64 × BitVec 64` (with fixed high 64
bits `hi0, hi1`) yields an injective family of `2^128` distinct start projections (`ld3Count`). -/
def tripleStartLo64 (base : State) (hi0 hi1 lo0 lo1 : BitVec 64) : State :=
  tripleStart base (hi0 +++ lo0) (hi1 +++ lo1)

end IsaWitness.Cycle.Proof.User.Structure
