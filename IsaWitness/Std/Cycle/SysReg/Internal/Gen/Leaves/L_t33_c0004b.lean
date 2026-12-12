module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0010
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-! Half of the okT proof for `CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5` (D215 split): the case `el2At sX.regs = false`. Every
`EL2Enabled()` test then has one live branch. Assembled in `L_t33_c0004`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okT_part_false_CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hW : ∀ l ∈ [Loc.bBitVec_64 .CNTP_CTL_EL0, Loc.bBitVec_64 .CNTHPS_CTL_EL2, Loc.bBitVec_64 .CNTHP_CTL_EL2], l ∈ W)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = false) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
  repeat' sys_step
  all_goals sys_mem

end IsaWitness.Std.Cycle.Proof.SysGen
