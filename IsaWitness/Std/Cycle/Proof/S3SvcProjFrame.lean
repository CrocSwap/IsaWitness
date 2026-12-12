/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.Bundle
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ProjFrame
public import IsaWitness.Std.Cycle.Proof.S3PcFrame
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.OutcomeFootprint

/-!
# SVC: the call state keeps the projected registers (pipeline D367 / A40, burn-5)

The census footprint of SVC over-approximates (`userLocs ∩ censusLocs`: GPRs, Z, NZCV, PC), so `ExecInvW` at it says
nothing about `projRegs`. The SVC program's exact writes are `[SEE]` (`svc_writes_see`, by the walker), so the
execution invariant can be run at the exact footprint `svcFp`, which misses every projected location and `_PC`
(`svcFp_projInert`, `svcFp_pcFree`). At a call state `u` there, `projRegs u = projRegs sX` and `u._PC = sX._PC`;
with `pc_reachExec` / pipeline's `projRegs_of_reachExec`, back to the cycle start.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The SVC program writes only `SEE` (the user-view locations in `Svc.effects.writes` are an over-approximation). -/
theorem svc_writes_see : ∀ c ∈ Forms.System.Svc.spec.cases, ∀ (real : Type) [SailReal real]
    (x : Forms.System.Svc.spec.Fields), (c.prog real x).Writes [Loc.bInt ArmFull.Bank_Int.SEE] := by
  effects_cases

/-- The exact SVC execution footprint. -/
@[expose] def svcFp : Footprint :=
  execWritesFp ([Loc.bInt ArmFull.Bank_Int.SEE] ++ callWrites [.checkSupervisorTrap, .callSupervisor, .branchTargetException])

/-- The calls are `Svc.effects.calls`. -/
theorem svcFp_calls : Forms.System.Svc.effects.calls = [.checkSupervisorTrap, .callSupervisor, .branchTargetException] :=
  rfl

theorem svcFp_projInert : svcFp.all projInert = true := by decide +kernel

theorem svcFp_pcFree : PcFree svcFp = true := by decide +kernel

theorem svcFp_taken : ∀ l ∈ [Loc.bInt ArmFull.Bank_Int.SEE], l ∈ takenLocs := by decide +kernel

theorem gapCtx_svc {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc0 : AccessDescriptor}
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc0) (hReach : ReachExec s sF sX drawn w) : GapCtx svcFp sX :=
  gapCtx_of_run H hReach _ _ svcFp_taken

/-- **SVC call state:** projected registers of the pre-decode state. -/
theorem projRegs_svc_call {sX u : State} (hI : ExecInvW svcFp sX u) : projRegs u = projRegs sX :=
  projRegs_of_execInvW hI svcFp_projInert

/-- **SVC call state:** the cycle-start PC. -/
theorem pc_svc_call {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) {u : State} (hI : ExecInvW svcFp sX u) : u.regs._PC = s.regs._PC :=
  callPc_eq_start H hReach hI svcFp_pcFree

end

end IsaWitness.Std.Cycle.Proof
