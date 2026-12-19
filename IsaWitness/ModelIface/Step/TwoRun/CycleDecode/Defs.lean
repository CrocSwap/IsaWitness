/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open ArmFull.Register
variable {real : Type} [SailReal real]
set_option autoImplicit false

/-- The decode body: `__DecodeA64` at the current `_PC`. -/
noncomputable def decodeBody (w : BitVec 32) : SailM Unit := do
  let pc ← (( do readReg _PC ) : SailM (BitVec 64))
  __DecodeA64 (real := real) (BitVec.toNat pc) w

end IsaWitness.ModelIface.Step.TwoRun
