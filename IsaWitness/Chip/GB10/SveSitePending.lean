/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveSiteImage
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Chip.GB10.SveSiteExample
set_option autoImplicit false

/-- The relocated word image with the default interrupt pending. -/
public noncomputable def pending (w : BitVec 32) : State :=
  let s := image w
  {s with regs := Register.__GIC_Pending.set (some (default : InterruptID)) s.regs}

end IsaWitness.Chip.GB10.SveSiteExample
