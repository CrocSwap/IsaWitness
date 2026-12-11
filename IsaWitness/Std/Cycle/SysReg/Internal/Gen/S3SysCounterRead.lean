/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadCntfrq
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadCntpct
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadCntvct
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadCtr
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadTpidr
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadTpidrro
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR


/-!
# S3: EL0 counter / ID system-register reads through `Call.sys`

`MRS Xt, <reg>` reached as `Call.sys (.read op0 op1 CRn CRm op2 t)` (the generic `AArch64_SysRegRead` dispatch)
for the EL0-readable timer, thread and ID registers (`CNTFRQ_EL0`, `CNTPCT_EL0`, `CNTVCT_EL0`, `CTR_EL0`,
`TPIDR_EL0`, `TPIDRRO_EL0`). Each read is an EL1/EL2 access trap (`ExcTakenDone`) or a register
read into `Xt` (`ExecW`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

variable {W : Footprint} {sX : IsaWitness.Std.State}

/-- Satisfiability witness for the full hypothesis set of the six `Call.sys` reads (`WriteFpOK W`, `nRW = 0`, and
the strong start state `Pt` quantifies over): the pilot state with `W = [SEE]`, `Xt = X0`. -/
theorem s3_sysCounterRead_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX sX ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 14 0 0 (0#5 : BitVec 5).toNat)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 14 0 1 (0#5 : BitVec 5).toNat)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 14 0 2 (0#5 : BitVec 5).toNat)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 0 0 1 (0#5 : BitVec 5).toNat)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 13 0 2 (0#5 : BitVec 5).toNat)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.read 3 3 13 0 3 (0#5 : BitVec 5).toNat)).run sX) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  exact ⟨_, _, hW, ha64, hStart,
    pt_iff.1 (sysRead_cntfrq_pt hW ha64 0#5) _ hStart, pt_iff.1 (sysRead_cntpct_pt hW ha64 0#5) _ hStart,
    pt_iff.1 (sysRead_cntvct_pt hW ha64 0#5) _ hStart, pt_iff.1 (sysRead_ctr_pt hW ha64 0#5) _ hStart,
    pt_iff.1 (sysRead_tpidr_pt hW ha64 0#5) _ hStart, pt_iff.1 (sysRead_tpidrro_pt hW ha64 0#5) _ hStart⟩

#print axioms s3_sysCounterRead_sat

end

end IsaWitness.Std.Cycle.Proof
