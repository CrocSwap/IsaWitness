module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2a
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2a

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
#sys_gen_roots ArmFull.Functions.MPAM3_EL3_read
#sys_gen_roots ArmFull.Functions.HaveAArch32EL
#sys_gen_roots ArmFull.Functions.AMEVCNTR0_EL0_read
#sys_gen_roots ArmFull.Functions.IsG1ActivityMonitorImplemented
#sys_gen_roots ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented
end

end IsaWitness.Std.Cycle.Proof.SysGen
