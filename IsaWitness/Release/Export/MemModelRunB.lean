/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public import IsaWitness.Release.Export.MemModelLinearizeCarrier
public import IsaWitness.Release.Export.MemModelRunData
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecEnd
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRun
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecSC
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Trace
public import IsaWitness.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.Thread
public section
/-!
# Option B (B6): Run-level memory-model consumer with `O-RunChain` discharged for explicit accesses

Replaces the restated `hchain : Conformance.RunChainObligation` premise of Option A
(`Release.Export.MemModelRun.seqAArch64_memory_of_run`) with the Option B multi-agent run-level
conformance premise `Conformance.ConformsRunV2B` (named premise: multi-agent `RealizesRunV2` +
`Cat.Consistent` + `BlocksAtBoundaries` for the same execution `ex`).

Trust accounting (reviewer-2 MED-2 / B5 MED):
* `O-RunChain` for explicit accesses is **discharged FROM `ConformsRunV2B` (named premise)** via
  B3–B5 (`LinearizeCarrier`, `LinearizeOb`, `ObsChain`), NOT discharged outright.
* Non-explicit / translation-walk read agreement with the chained memory `memAt R i`
  (`SideAt R i x m'`) remains an explicit input (handled separately by B7 / `Side`).
* `O-OSAtomic` (`Conformance.OSAtomicObligation (RunOfB ExecutesRun) StepOK`) remains a named
  premise parameterized by `StepOK` (a fact about the operating system, given from outside).
* Option A (`Release.Export.MemModelRun`) is left intact for backward compatibility.
-/

namespace IsaWitness.Release.Export.MemModelRunB
set_option autoImplicit false
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge

/-- One step of a Sail-format run for Option B: a hardware cycle (its bridge trace, initial state
`s0`, and hardware memory `m'`), or an atomic OS/environment step with its byte writes. -/
inductive SailStepB where
  | cycle (x : HwTrace) (s0 : IsaWitness.Std.Kit.Closure.St) (m' : Mem)
  | atomic (who : IsaWitness.Std.MemModel.Conformance.AtomicAgent) (writes : List (Addr × BitVec 8))

/-- A Sail-format run for Option B: initial memory and steps in order. -/
structure SailRunB where
  init : Mem
  steps : List SailStepB

/-- Convert `Conformance.AtomicAgent` to `Bridge.RunAgent`. -/
@[expose] def atomicAgentToBridge : IsaWitness.Std.MemModel.Conformance.AtomicAgent → RunAgent
  | .os => .os
  | .env => .env

/-- Convert a `SailStepB` (dropping `s0`/`m'`) to `Bridge.RunStep`. -/
@[expose] def SailStepB.toBridge : SailStepB → RunStep
  | .cycle x _ _ => .cycle x
  | .atomic who ws => .atomic (atomicAgentToBridge who) ws

/-- Convert a `SailRunB` to `Bridge.RunTrace`. -/
@[expose] def SailRunB.toBridge (R : SailRunB) : RunTrace :=
  ⟨R.init, R.steps.map IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge⟩

/-- Convert a `SailRunB` to `Conformance.HwRunTrace` (via `toBridge`). -/
@[expose] def SailRunB.toIface (R : SailRunB) : IsaWitness.Std.MemModel.Conformance.HwRunTrace :=
  R.toBridge.toIface

end IsaWitness.Release.Export.MemModelRunB
