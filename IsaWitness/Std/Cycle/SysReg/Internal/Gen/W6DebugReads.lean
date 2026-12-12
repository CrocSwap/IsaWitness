module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w6_54d73d
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w6_59f586

/-! Debug communications reads finish with a terminal X[t] write.
The generator collects an empty write list for these roots. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public theorem okT_DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf :=
  okT.ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf W sX hFp ha64 hd (by simp) hT

public theorem okT_DBGDTR_EL0_SysRegRead_59f5860954a90673 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673 :=
  okT.ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673 W sX hFp ha64 hd (by simp) hT

end IsaWitness.Std.Cycle.Proof.SysGen
