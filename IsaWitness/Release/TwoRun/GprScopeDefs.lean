/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.GprScope
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The general-register vector `X0 … X30` as one register. -/
def gprAll : RegisterRef Regs (Vector (BitVec 64) 31) where
  get r := r.gpr
  set v r := { r with gpr := v }

end IsaWitness.Release.TwoRun.GprScope
