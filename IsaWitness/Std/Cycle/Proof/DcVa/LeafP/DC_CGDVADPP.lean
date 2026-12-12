module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
public import IsaWitness.Std.Cycle.Proof.DcVa.KitStepsP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitStepsP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitIcP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcHelpP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP

/-! # Leaf `DC_CGDVADP` in the census shape (SysInstrErrors item 6) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

set_option maxHeartbeats 2000000 in
/-- `DC CGDVADP` from every census call state (`ExecInvP` / projection / `TakenRegs`), under `DcTranslateContractP`. -/
theorem leaf_DC_CGDVADPP (hDc : DcTranslateContractP W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3
  dc_stepsP

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
