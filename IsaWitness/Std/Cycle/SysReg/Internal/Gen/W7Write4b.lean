module
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Ctl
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

/-! Half of the okTimer proof for `CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5` (D215 split): the case `el2At sX.regs = false`. Assembled in `W7Write4`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okTimer_part_false_CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = false) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
  have hx : Ps W sX (X_read t 64) := by
    have hn : t.toNat < 2^5 := by omega
    have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
    rw [he]
    exact ps_x_read64 W sX _
  repeat' (first
    | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_))
    | (sys_phead __set_CNTHPS_CTL_EL2; exact terminal_CNTHPS_CTL_EL2 _)
    | (sys_phead __set_CNTHP_CTL_EL2; exact terminal_CNTHP_CTL_EL2 _)
    | (sys_phead __set_CNTP_CTL_EL0; exact terminal_CNTP_CTL_EL0 _)
    | sys_step)
  all_goals exact fun _ h => nomatch h

end IsaWitness.Std.Cycle.Proof.SysGen
