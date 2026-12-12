module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime

/-!
Decision 148: a GPR write at a symbolic index is a TERMINAL write (`pt_writeReg`: no `W` membership), so the
EL0-readable MRS roots, whose `X[t]` write is their last effect, close in terminal mode (`okT`) with an empty write
list. `okT.write_gpr` / `okT.set_R` are the generator's terminal callee lemmas for that write.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 1000000

public section

theorem okT.ArmFull.Functions.write_gpr {W : Footprint} {sX : State} (_hFp : WriteFpOK W)
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.write_gpr n v) := by
  unfold _root_.ArmFull.Functions.write_gpr
  split <;> sys_wr

theorem okT.ArmFull.Functions.set_R {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) (v : BitVec 64) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.set_R n v) := by
  unfold _root_.ArmFull.Functions.set_R
  exact okT.ArmFull.Functions.write_gpr hFp ha64 n v

theorem okW.ArmFull.Functions.write_gpr {W : Footprint} {sX : State} (_hFp : WriteFpOK W)
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) (v : BitVec 64) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.write_gpr n v) := by
  unfold _root_.ArmFull.Functions.write_gpr
  split <;> sys_wr

theorem okW.ArmFull.Functions.set_R {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) (v : BitVec 64) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.set_R n v) := by
  unfold _root_.ArmFull.Functions.set_R
  exact okW.ArmFull.Functions.write_gpr hFp ha64 n v

theorem okW.ArmFull.Functions.read_gpr {W : Footprint} {sX : State} (_hFp : WriteFpOK W)
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.read_gpr n) := by
  unfold _root_.ArmFull.Functions.read_gpr
  split <;> exact g_of_pw (pw_readReg _)

theorem okW.ArmFull.Functions.get_R {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (n : Nat) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.get_R n) := by
  unfold _root_.ArmFull.Functions.get_R
  exact okW.ArmFull.Functions.read_gpr hFp ha64 n

end

end IsaWitness.Std.Cycle.Proof.SysGen
