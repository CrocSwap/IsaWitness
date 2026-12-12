/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem xReadBound (W : Footprint) (sX : State) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX (X_read t 64) := by
  have hn : t.toNat < 2^5 := by omega
  let i := BitVec.ofNat 5 t.toNat
  have he : t = (i.toNat : Int) := by
    dsimp [i]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    omega
  rw [he]
  exact ps_x_read64 W sX i

/-! At EL0 commute the X read past the second PSTATE read. This exposes
a single read-modify-write for each of the three flags. -/
theorem okPState.ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d (W : Footprint) (sX : State) :
    RootOK W sX _root_.ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d := by
  intro el op0 op1 crn op2 crm t ht
  unfold GT _root_.ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d
  have hx := xReadBound W sX t ht
  repeat' (first | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_)) | sys_step)

theorem okPState.ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8 (W : Footprint) (sX : State) :
    RootOK W sX _root_.ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8 := by
  intro el op0 op1 crn op2 crm t ht
  unfold GT _root_.ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8
  have hx := xReadBound W sX t ht
  repeat' (first | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_)) | sys_step)

theorem okPState.ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d (W : Footprint) (sX : State) :
    RootOK W sX _root_.ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d := by
  intro el op0 op1 crn op2 crm t ht
  unfold GT _root_.ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d
  have hx := xReadBound W sX t ht
  repeat' (first | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_)) | sys_step)

end
end IsaWitness.Std.Cycle.Proof.SysGen
