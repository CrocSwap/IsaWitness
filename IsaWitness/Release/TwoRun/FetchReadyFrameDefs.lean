/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The general registers after `writeX64 d x` over `r`. -/
@[expose] def gprOf (d : BitVec 5) (x : BitVec 64) (r : Regs) : Vector (BitVec 64) 31 :=
  if d.toNat = 31 then r.gpr else r.gpr.setIfInBounds d.toNat x

end IsaWitness.Release.TwoRun
