/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.GicCut4
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteXPin
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public theorem wrapWrite_crn12_key4 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 3 4 12 11 7 t) := by
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp (config := {decide := true}) only [↓reduceIte, pure_bind]
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun x _ => ?_)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same (ge_monadLift (g_of_ps pmuCounterMask_ps)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun _ _ => ?_)
  refine ge_bind_post ?_ (fun _ => ?_)
  · split
    · refine ge_xread_pin t ht (fun v _ => ?_)
      have hv : ∀ v : BitVec 64, Pt W sX (X_set t 64 v) := by
        have hn : t.toNat < 2^5 := by omega
        have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
        rw [he]
        exact pt_x_set64 W sX _
      exact ge_bind_post (ge_monadLift (g_of_pt (hv _))) (fun _ => ge_pure _ (fun _ h => h))
    · exact ge_pure _ (fun _ h => le_execW h)
  refine ge_bind_post (ge_monadLift (g_of_pw (pw_readReg _))) (fun ps => ?_)
  exact ge_crn12_cut4 ps.EL t _
end IsaWitness.Std.Cycle.Proof.SysGen
