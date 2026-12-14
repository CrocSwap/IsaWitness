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

-- Handle the frequent pure, register and bind cases before the general tag solver.
local macro "#post_tags " fn:ident : command => `(command|
  #prop_gen $fn IsaWitness.Std.UserView.Decode.MsrTags.Body
    IsaWitness.Std.UserView.Decode.MsrTags.Known by
      repeat' (first
        | (ev_head Bind.bind; refine bind_keeps ?_ (fun _ => ?_))
        | (ev_head Pure.pure; exact pure_keeps _)
        | (ev_head ArmFull.readReg; exact fun _ => trivial)
        | (ev_head ArmFull.writeReg; exact fun _ => trivial)
        | (ev_head ite; refine msr_ite (fun _ => ?_) (fun _ => ?_))
        | ev_known IsaWitness.Std.UserView.Decode.MsrTags.Known
        | tag_step
        | ev_unfold_head))

#post_tags ArmFull.Functions.X_set

#post_tags ArmFull.Functions.DBGDSCRint_read
#post_tags ArmFull.Functions.DBGDSCRint_write
#post_tags ArmFull.Functions.DBGDSCRext_read
#post_tags ArmFull.Functions.DBGDSCRext_write
#post_tags ArmFull.Functions.EDSCR_read
#post_tags ArmFull.Functions.EDSCR_write
#post_tags ArmFull.Functions.DBGDTR_EL0_read__1
#post_tags ArmFull.Functions.DBGOSLSR_read
#post_tags ArmFull.Functions.DBGOSLSR_write
#post_tags ArmFull.Functions.AArch64_ClearEventCounters
#post_tags ArmFull.Functions.AArch64_PMUSwIncrement



end IsaWitness.Std.UserView.Decode.MsrTags
end
