/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.OffStmt
import IsaWitness.ModelIface.Arch.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Debug and profiling units "off" (statements, draft 1)

With debug quiet, Statistical Profiling (SPE) off, the PMU disabled, branch recording (BRBE) not
allowed and
halting not allowed, the hooks the model runs on every instruction leave the machine as it was,
apart from
named model-internal bookkeeping, and raise no debug event.

Every premise is a model query (`IsaWitness.Std.Exception.Drive.Keeps`: the query runs, returns the
value,
and keeps registers, memory, tags and events) or a register field the model's own guard reads. Each
is stated
for every state with the same registers, memory, tags and events (`Same`), because the hooks advance
the
choice counters before they ask.

Model-internal bookkeeping a hook may write while the units are off (named, never dropped):
* `__last_branch_valid` (written by `BRBEBranch` with the value of its `BranchRecordAllowed` check);
* `PMUEventAccumulator` (written by `PMUEvent` whenever the PMU is implemented and an event type
matches,
  consumed only by `AArch64_PMUCycle` when the PMU is enabled);
* `EDSCR.PipeAdv` (set by `__InstructionExecute` on every instruction);
* the choice counters (`choiceOcc`), advanced by the hooks' labelled draws.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Keeps Same)
open ArmFull.Register (SPESampleInFlight PMCR_EL0 MDCR_EL2 PMUEventAccumulator __last_branch_valid
    EDECR MDSCR_EL1)

namespace IsaWitness.Std.Debug
set_option autoImplicit false

theorem UserCtx.of_ready {f : Form} {s : State} (h : UserReady f s) : UserCtx s :=
  ⟨h.el0, h.aarch64, h.noAArch32Above, h.securityEncoding, h.aa64el0, h.census.pmuCounters⟩

end IsaWitness.Std.Debug
