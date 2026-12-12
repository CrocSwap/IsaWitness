/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
public import IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
public import IsaWitness.Std.Cycle.Proof.DcVa.IcTranslateP
public import IsaWitness.Std.Cycle.Proof.DcVa.IC
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.DcVa.DC
import all IsaWitness.Std.Cycle.Proof.DcVa.IC
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # Census-shape helpers of the DC / IC drivers: IsInHost, HaveSecureState, DCInstNeedsTranslation (SysInstrErrors item 6)

`g_dcByVaP` / `g_icPoUP`: `AArch64_DC` at every by-VA scope and `AArch64_IC__1 _ PoU` at `GP`, under
`DcTranslateContractP`. `dc_stepsP` is `dc_steps` over `sys_stepP`, extended here with the DcVa heads at their
census-shape atoms. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem g_icNeedsP {Iw E : State → Prop} (o : CacheOpScope) :
    G (ExecInvP W sX) (ExecInvP W sX) Iw E (ICInstNeedsTranslation o) := by
  unfold ICInstNeedsTranslation; rw [impdef_icNeeds]; exact g_pure _ (fun _ h => h)

theorem g_assert_trueP {Iw E : State → Prop} (m : String) :
    G (ExecInvP W sX) (ExecInvP W sX) Iw E (ArmFull.assert true m) := fun _ h => h

set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_stepP) => `(tactic| first
  | (ev_head ASID_read; exact g_asidP)
  | (ev_head VMID_read; exact g_vmidP)
  | (ev_head CACHE_OP; exact g_of_psP (ps_cacheOpP _))
  | (ev_head undefined_CacheRecord; exact g_of_psP (ps_undefCacheP _))
  | (ev_head undefined_SecurityState; exact g_of_psP (ps_undefSecP _)))
set_option maxHeartbeats 2000000 in
theorem g_isInHostP : GP W sX (IsInHost ()) := by
  unfold IsInHost; repeat' sys_stepP

set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_stepP) => `(tactic| first
  | (ev_head IsInHost; exact g_isInHostP))
set_option maxHeartbeats 2000000 in
theorem g_haveSecureStateP : GP W sX (HaveSecureState ()) := by
  unfold HaveSecureState; repeat' sys_stepP

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
