module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_55e847
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_be6aed
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_fb04d1
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_11d34f
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_8db93f
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_7638cc
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_378b82
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_ace2a1
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_9fc9c2
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_270554
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_9f7317
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_c7849b
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_w5_130fc2

/-! AMU group 1 reads finish with a terminal X[t] write.
The generator collects an empty write list for these roots. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public theorem okT_AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8 :=
  okT.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01 :=
  okT.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc :=
  okT.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 :=
  okT.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 W sX hFp ha64 hd (by simp) hT

public theorem okT_AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) : RootOK W sX _root_.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 :=
  okT.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 W sX hFp ha64 hd (by simp) hT

end IsaWitness.Std.Cycle.Proof.SysGen
