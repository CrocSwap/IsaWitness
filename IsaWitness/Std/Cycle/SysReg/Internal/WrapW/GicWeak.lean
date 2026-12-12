/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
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
import IsaWitness.Std.Kit.Memory.Internal.Security
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.Run

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! The source register can already have been rewritten at dispatch.
These queries keep the weak execution invariant. -/
public theorem gic_sre {W : Footprint} {sX : State} :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (ICC_SRE_EL1_read ()) := by
  unfold ICC_SRE_EL1_read undefined_ICC_SRE_EL1_Type
  refine g_bind_same (g_of_pw (pw_bind (pw_occLabel _) fun _ => pw_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)) (fun _ => ?_)
  refine g_bind_same ?_ (fun _ => g_of_pw (pw_ite _ (pw_readReg _) (pw_readReg _)))
  intro s hs
  have h32 := ((cycleExecReady_iff s).1 hs.1).1.user.noAArch32Above
  have hfr := IsaWitness.Std.Translate.Proof.elUsing_frame EL3 s
  rw [Regime.bind_okS (Regime.elUsing_run EL3 s Regime.el3_ne), Mem.elUsing3_false s h32]
  exact execW_same hfr.1 hfr.2.1 hfr.2.2.2.2.2.2 hs

public theorem gic_edscr {W : Footprint} {sX : State} :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (EDSCR_read ()) := by
  intro s hs
  rw [Exception.edscr_read_run]
  exact hs

public theorem gic_undef {W : Footprint} {sX : State} :
    G (ExecW sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (sailThrow (.Error_Undefined ()) : SailM Unit) := fun _ hs =>
  ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs⟩

end IsaWitness.Std.Cycle.Proof.SysGen
