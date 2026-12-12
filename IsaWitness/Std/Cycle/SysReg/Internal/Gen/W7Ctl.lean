module
import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3

/-! The timer setters each perform two writes. Use terminal mode from
the first write onward so no register membership is required. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem terminal_CNTHVS_CTL_EL2 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTHVS_CTL_EL2 v) := by
  unfold __set_CNTHVS_CTL_EL2
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

public theorem terminal_CNTHV_CTL_EL2 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTHV_CTL_EL2 v) := by
  unfold __set_CNTHV_CTL_EL2
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

public theorem terminal_CNTV_CTL_EL0 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTV_CTL_EL0 v) := by
  unfold __set_CNTV_CTL_EL0
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

public theorem terminal_CNTHPS_CTL_EL2 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTHPS_CTL_EL2 v) := by
  unfold __set_CNTHPS_CTL_EL2
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

public theorem terminal_CNTHP_CTL_EL2 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTHP_CTL_EL2 v) := by
  unfold __set_CNTHP_CTL_EL2
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

public theorem terminal_CNTP_CTL_EL0 {W : Footprint} {sX : State} (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (__set_CNTP_CTL_EL0 v) := by
  unfold __set_CNTP_CTL_EL0
  repeat' (first
    | (sys_bind_head ArmFull.writeReg; refine g_bind_post ?_ (fun _ => ?_))
    | sys_step)

end IsaWitness.Std.Cycle.Proof.SysGen
