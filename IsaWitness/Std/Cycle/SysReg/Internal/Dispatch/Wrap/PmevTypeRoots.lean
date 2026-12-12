/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevTypeStop
import IsaWitness.Std.Cycle.Proof.DcVa.El2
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

public theorem pmevRoot_c20edd6d6b9803a3 {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX) :
    RootOK W sX PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3 := by
  intro el op0 op1 crn op2 crm t _
  refine g_post (Is := fun _ => False) (fun _ h => h.elim) ?_
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
  iterate 4 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  simp only [hp, en, EL0, beq_self_eq_true, ↓reduceIte]
  exact typeGate hFp ha64 hP _ _ _

public theorem pmevRoot_b0eea7edf1a1fecf {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX) :
    RootOK W sX PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf := by
  intro el op0 op1 crn op2 crm t _
  refine g_post (Is := fun _ => False) (fun _ h => h.elim) ?_
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
  iterate 4 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  simp only [hp, en, EL0, beq_self_eq_true, ↓reduceIte]
  exact typeGate hFp ha64 hP _ _ _

end IsaWitness.Std.Cycle.Proof.SysGen
