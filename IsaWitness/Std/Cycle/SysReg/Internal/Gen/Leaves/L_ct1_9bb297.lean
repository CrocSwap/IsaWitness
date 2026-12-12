module
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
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
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0338

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
#sys_gen_t ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f

/-- **`RootOK`** for `DCZID_EL0_SysRegRead_9bb2971f34b1558f` from the okT root (empty write list; no GPR-in-W premise; DISPRES W9). -/
theorem rootOKT_DCZID_EL0_SysRegRead_9bb2971f34b1558f {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) :
    RootOK W sX _root_.ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f :=
  fun el op0 op1 CRn op2 CRm t ht =>
    okT.ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f W sX ctx.fp ctx.a64 ctx.wd (fun _ h => nomatch h) el op0 op1 CRn op2 CRm t ht
end

end IsaWitness.Std.Cycle.Proof.SysGen
