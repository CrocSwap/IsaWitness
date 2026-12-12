module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadKit
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2

/-! D294 summary of `AArch64_CheckNVCondsIfCurrentEL` for the system-register wrapper (decision 289): the generator's okS/okT lemma,
cited by the wrapper case modules instead of re-unfolding. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
#sys_gen_roots ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL
end

end IsaWitness.Std.Cycle.Proof.SysGen
