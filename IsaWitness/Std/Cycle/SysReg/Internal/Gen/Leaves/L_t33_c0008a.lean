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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0008a00
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0008a01
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0008a10
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_t33_c0008a11

/-! The `el2At sX.regs = true` half of the okT proof for `CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc` (D215 split), assembled from the four
`HCR_EL2.{E2H, TGE}` cases `L_t33_c0008a00` to `a11`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okT_part_true_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W) (hW : ∀ l ∈ ([] : List Loc), l ∈ W)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = true) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t) := by
  have h2 : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
  rcases h2 (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sX.regs)) with hH | hH <;>
    rcases h2 (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sX.regs)) with hG | hG
  · exact okT_part_true_00_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE hH hG
  · exact okT_part_true_01_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE hH hG
  · exact okT_part_true_10_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE hH hG
  · exact okT_part_true_11_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc W sX hFp ha64 _hd hW el op0 op1 CRn op2 CRm t ht hE hH hG

end IsaWitness.Std.Cycle.Proof.SysGen
