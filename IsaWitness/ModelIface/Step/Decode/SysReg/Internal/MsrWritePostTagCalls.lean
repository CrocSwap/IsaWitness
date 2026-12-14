/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrWriteResultTags

public import IsaWitness.ModelIface.Step.Shims

noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode.MsrTags

/-- A direct GPR write returns at every register index used by Sail. -/
theorem Known.ArmFull.Functions.write_gpr (n : Nat) (v : BitVec 64) : Body
  (_root_.ArmFull.Functions.write_gpr n v) := by
  unfold _root_.ArmFull.Functions.write_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => exact fun _ => trivial
  | _ + 30 => exact fun _ => trivial

#tag_gen ArmFull.Functions.X_set

#tag_gen ArmFull.Functions.DBGDSCRint_read
#tag_gen ArmFull.Functions.DBGDSCRint_write
#tag_gen ArmFull.Functions.DBGDSCRext_read
#tag_gen ArmFull.Functions.DBGDSCRext_write
#tag_gen ArmFull.Functions.EDSCR_read
#tag_gen ArmFull.Functions.EDSCR_write
#tag_gen ArmFull.Functions.DBGDTR_EL0_read__1
#tag_gen ArmFull.Functions.DBGOSLSR_read
#tag_gen ArmFull.Functions.DBGOSLSR_write
#tag_gen ArmFull.Functions.AArch64_ClearEventCounters
#tag_gen ArmFull.Functions.AArch64_PMUSwIncrement



end IsaWitness.Std.UserView.Decode.MsrTags
end
