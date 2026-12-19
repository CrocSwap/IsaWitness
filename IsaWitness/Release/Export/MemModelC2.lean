/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.Core
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public section
/-!
# The memory-model consumer theorem, composed with the AX bridge (D1710)

`Conformance.seqAArch64_memory_of_conformsTraceV2` takes the bridge obligations O-B3b and O-B3c as
hypotheses, and the V2 O-B3c the bridge discharges for an arbitrary predicate is only
`ObsIsReplay`. `seqAArch64_memory_of_sail` instantiates them: O-B3b with
`Bridge.singlePE_obligationV2`, and the user-cycle predicate with the RUN-LEVEL
`Bridge.UserCycleSCRun` of `ArmFull.Functions.__TopLevel` (via `Bridge.b3_userCycleSCRun`).

It rests only on `ConformsTraceV2` (C2), `SailFormat` (the deployment's traces are the bridge's
Sail-format traces), `HwISA` (Doug D1684, with `Side`'s scope), `Covered`/`InRange` of the logs, and
O-Linux (`LinuxTraceStepAtomicityObligation`, still OPEN, for Doug). Scope: single-agent
deployments (`ConformsTraceV2` over these traces is false when another agent writes a read byte).

`hw x` is the hardware's initial architectural state and memory for the run `x` (the `s0`, `m'`
of `HwISA`). The V2 O-B3c slot has no `Executes` argument, so the run-level predicate enters it as
`Executes tr → RunSC hw tr`; for an executed trace that is `RunSC hw tr`.

This module lives in `Release` because only `Release` may import both export roots (rwcheck C8),
and a `Bridge` import of `Conformance` (or the reverse) would make the imported module
foundational (C2/C7). It changes neither.
-/

namespace IsaWitness.Release.Export.MemModelC2
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

/-- The run-level user-cycle predicate on C2 traces: the trace is the bridge trace `x`, and the
Sail cycle from `x`'s initial state with `x`'s memory is the hardware's run (`UserCycleSCRun`). -/
@[expose] def RunSC {real : Type} [Sail.SailReal real]
    (hw : HwTrace → IsaWitness.Std.Kit.Closure.St × Mem) (tr : Conformance.HwTrace) : Prop :=
  ∃ x, tr = toIface x ∧
    UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) x (hw x).1 (hw x).2

/-- **The memory-model consumer theorem over Sail-format traces** (D1710): C2 + `SailFormat` +
`HwISA` (D1684) + `Covered`/`InRange` + O-Linux, for the run-level user-cycle predicate.
The two conjuncts differ in strength (reviewer-2). Conjunct 1 (an `rf`-total realizing execution
that is `Sequential`) is proved from C2 and O-B3b. Conjunct 2 (`SeqAArch64Memory tr`) is O-Linux
(`hLinux`) applied at the run-level predicate `RunSC`; it is NOT proved from C2, and
`SeqAArch64Memory` is the caller's predicate until the deployment instantiates it
(`docs/memmodel/O-LINUX.md`). -/
theorem seqAArch64_memory_of_sail {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (Executes SeqAArch64Memory : Conformance.HwTrace → Prop)
    (hC2 : Conformance.ConformsTraceV2 C Executes) (hfmt : SailFormat Executes)
    (hw : HwTrace → IsaWitness.Std.Kit.Closure.St × Mem)
    (hisa : ∀ x, Executes (toIface x) →
      HwISA (ArmFull.Functions.__TopLevel (real := real) ()) x (hw x).1 (hw x).2)
    (hcov : ∀ x, Executes (toIface x) → ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ x, Executes (toIface x) → ∀ e ∈ x.log, Thread.InRange e)
    (hLinux : Conformance.LinuxTraceStepAtomicityObligation Executes
      (RunSC (real := real) hw) SeqAArch64Memory) :
    ∀ tr, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier, Conformance.RealizesTraceV2 C.variant tr ex ∧
        SinglePE.Sequential C.variant ex) ∧ SeqAArch64Memory tr := by
  have hB3c : Conformance.BridgeTraceUserSCRunObligationV2 C.variant
      (fun tr => Executes tr → RunSC (real := real) hw tr) := by
    intro tr _ _ _ hx
    obtain ⟨x, rfl⟩ := hfmt tr hx
    exact ⟨x, rfl, b3_userCycleSCRun C Executes hC2 x hx (hcov x hx) (hrange x hx)
      (hw x).1 (hw x).2 (hisa x hx)⟩
  exact Conformance.seqAArch64_memory_of_conformsTraceV2 C Executes
    (fun tr => Executes tr → RunSC (real := real) hw tr) SeqAArch64Memory hC2
    (singlePE_obligationV2 C.variant Executes hfmt) hB3c
    (fun tr hx hst hsc => hLinux tr hx hst (hsc hx))

end IsaWitness.Release.Export.MemModelC2
