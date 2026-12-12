/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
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
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-! Supply the strong X_read fact before the four PSTATE read-modify-write
steps. This fixes the intermediate invariant of g_bind_same and lets sys_rmw
chain the remaining writes in terminal mode. -/
private theorem xReadBound (W : Footprint) (sX : State) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX (X_read t 64) := by
  have hn : t.toNat < 2^5 := by omega
  let i := BitVec.ofNat 5 t.toNat
  have he : t = (i.toNat : Int) := by
    dsimp [i]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    omega
  rw [he]
  exact ps_x_read64 W sX i

theorem okT.ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410 {W : Footprint} {sX : State}
    (_hC : GapCtx W sX) (_hFp : WriteFpOK W) (_hWd : W.Pairwise Exception.Disj)
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) :
    RootOK W sX _root_.ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410 := by
  intro el op0 op1 crn op2 crm t ht
  unfold GT _root_.ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410
  have hx := xReadBound W sX t ht
  repeat' (first | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_)) | sys_step)

theorem okT.ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414 {W : Footprint} {sX : State}
    (_hC : GapCtx W sX) (hFp : WriteFpOK W) (_hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    RootOK W sX _root_.ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414 := by
  intro el op0 op1 crn op2 crm t ht
  unfold GT _root_.ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414
  have hx := xReadBound W sX t ht
  repeat' (first | (sys_first_is X_read; refine g_bind_same (g_of_ps hx) (fun _ => ?_)) | sys_step)

end
end IsaWitness.Std.Cycle.Proof.SysGen
