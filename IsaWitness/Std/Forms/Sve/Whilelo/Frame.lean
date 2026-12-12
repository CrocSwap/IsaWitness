/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem flagsFrame (v : BitVec 4) : Footprint.Frames [.nzcv] (AddSubImm.setNZCV v) := by
  intro r
  simp [Footprint.restore, Loc.copy, AddSubImm.setNZCV]

end IsaWitness.Std.Forms.Sve.Whilelo
end
