/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.ReturnFields

/-! Encoding of the register return through X30. -/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-- `RET X30` encodes as `0xd65f03c0`. -/
theorem retX_encode : Impl.Forms.Branch.RET.data.encode retX = 0xd65f03c0#32 := by decide

end IsaWitness.Release.TwoRun
