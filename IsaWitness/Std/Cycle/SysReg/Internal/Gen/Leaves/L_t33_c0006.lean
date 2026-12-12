module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0010
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0006a
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0006b

/-! okT for `CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c`, stated by hand (D215). The statement is the generator's: `#sys_gen_t` harvests the
write set `[CNTV_CTL_EL0, CNTHVS_CTL_EL2, CNTHV_CTL_EL2]` into `hW`. The proof is split on `el2At sX.regs`, with the halves in
`L_t33_c0006a` / `L_t33_c0006b`, so that each module stays under the 60 s budget. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okT.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hW : ∀ l ∈ [Loc.bBitVec_64 .CNTV_CTL_EL0, Loc.bBitVec_64 .CNTHVS_CTL_EL2, Loc.bBitVec_64 .CNTHV_CTL_EL2], l ∈ W)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c el op0 op1 CRn op2 CRm t) := by
  cases hE : SimdAccess.el2At sX.regs
  · exact okT_part_false_CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE
  · exact okT_part_true_CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE

end IsaWitness.Std.Cycle.Proof.SysGen
