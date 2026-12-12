/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
namespace IsaWitness.Std.UserView.Decode.V2
set_option maxRecDepth 16000

private theorem kr_mrs_pmcr_export :
    KeepsEl0Read (__IMPDEF_boolean "the implementation includes a PMU event export bus") := by
  exact kr_pure _

private theorem kr_mrs_pmcr (value : BitVec 64) : KeepsEl0Read (__get_PMCR_EL0 value) := by
  unfold __get_PMCR_EL0
  repeat' (first | kr_step_no_unfold_v2 | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact kr_mrs_pmcr_export))

macro "mrs_read_step_v2 " h0:term:max h31:term:max : tactic => `(tactic| first
  | ks_step_no_unfold_v2
  | (ev_head ArmFull.Functions.X_set;
     exact kse_of_ku (ku_x_set _ _ _ $h0 $h31 (Or.inr rfl)))
  | (ev_head ArmFull.Functions.AArch64_ImpDefSysRegRead; exact kse_of_ksr (ksr_of_kr (kr_impdef_sysRegRead _ _ _ _ _ _)))
  | (ev_head Bind.bind; refine kse_bind_read ?_ (fun _ => ?_); first
      | (ev_head ArmFull.Functions.__get_PMCR_EL0; exact ksr_of_kr (kr_mrs_pmcr _))
      | (ev_head ArmFull.Functions.DBGDTR_EL0_read__1; exact ksr_of_kr kr_dbgdtr_el0_read__1)
      | (ev_head ArmFull.Functions.AMEVCNTR0_EL0_read; exact ksr_of_kr (kr_amevcntr0_el0_read _)))
  | split)

end IsaWitness.Std.UserView.Decode.V2
end
