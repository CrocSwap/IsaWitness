module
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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7WriteCVVa
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7WriteCVVb

/-! okTimer for `CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab` with the generator's statement (D215). The proof is split on `el2At sX.regs`
(`W7WriteCVVa` / `W7WriteCVVb`) to keep each module under the 60 s budget. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okTimer.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab el op0 op1 CRn op2 CRm t) := by
  cases hE : SimdAccess.el2At sX.regs
  · exact okTimer_part_false_CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab W sX hFp ha64 _hd el op0 op1 CRn op2 CRm t ht hE
  · exact okTimer_part_true_CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab W sX hFp ha64 _hd el op0 op1 CRn op2 CRm t ht hE

end IsaWitness.Std.Cycle.Proof.SysGen
