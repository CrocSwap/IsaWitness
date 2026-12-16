/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.SinglePE

/-!
# Generic L1 Hardware Conformance Statement & Consumer-First W1 Interface (D1629/D1631)

100% chip-agnostic (zero chip names, no Lean `axiom`, zero `sorry`):

- `HwRun`: abstract hardware run record aligned with `OSWitness.Deploy.RealRun`
  at the event-trace boundary (refined by AX-bridge `O-B3a`).
- `Realizes`: named L1 realization predicate (NOT a free caller parameter of
  `Conforms`; refined by AX-bridge `O-B3a`).
- `Conforms`: ONE generic L1 hardware conformance statement for ANY admissible
  chip configuration `C : ChipMemConfig` (mixed-size is `C.variant.mixed`),
  parameterized only by the deployment's G-exec-gated `Executes : HwRun → Prop`.
- `seqAArch64_memory_of_conforms`: consumer-first W1 split theorem showing
  `Conforms C Executes` + L1 T1 (`SinglePE.singlePE_consistent_implies_sequential`)
  + explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`) imply
  sequential single-PE memory semantics and the memory portion of `SeqAArch64`.

## C2 Premise List (Observed-Trace Bridge, D1631 / D1684)

* `SingleThread` (`tr.singleThreaded` / `SinglePE.SinglePEExec`): single-PE execution
  with no concurrent threads or DMA agents. `ConformsTraceV2` over Sail-format
  single-agent traces is claimed only for single-agent deployments (another thread
  or DMA writing a read byte is not in `x.log` and makes the premise false).
* `HwISA` (Doug D1684; `Bridge.HwISA p x s0 m'`,
  `IsaWitness.Std.MemModel.Bridge.ExecRun`): the hardware ran the Sail cycle `p`
  from its initial architectural state `s0` with some memory `m'`. That run logged
  the trace's log, its explicit read bytes (replayed from `m'`) are the trace's
  observations, and its other reads agree with the trace's memory (`Side`).
  `Side`'s scope: instruction fetches and translation-table walks are not events of
  the cat port, so no consistency axiom constrains them. `Side` therefore excludes
  self- or cross-modifying code without the `IC` + `ISB` protocol, stale-TLB or
  walk-incoherence effects, and concurrent DMA / IOMMU masters (per D1629, these
  premises are chip-agnostic here and discharged at L2 for GB10). With
  `Cat.Consistent` and `ReadLogged`, it gives
  `UserCycleSCRun` (`Bridge.topLevel_userCycleSCRun`): the Sail cycle from `s0`
  with the trace's memory is the hardware's run (result and final state up to the
  memory replay) and logs the trace's log.

> **Consumer-site note (Reviewer-2 C2 MED)**: `UserCycleSCRun` and
> `SeqAArch64Memory` are caller-chosen predicates at L1 until `OSWitness`
> instantiates them to the concrete EL0 user-cycle and `SeqAArch64` memory
> definitions and discharges `O-B3a`, `O-B3b`, `O-B3c`, and `O-Linux`.
-/
namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- **Consumer-First W1 Split Theorem (D1631)**:
    Generic chip conformance (`Conforms C Executes`) + L1 T1 (`SinglePE`) +
    explicit named OPEN obligations (`O-B3a`, `O-B3b`, `O-B3c`, `O-Linux`)
    imply sequential single-PE semantics (`SinglePE.Sequential`) and
    `SeqAArch64Memory` for every single-threaded executed run.
    Note: `UserCycleSCRun` and `SeqAArch64Memory` are caller-chosen at L1 until
    `OSWitness` instantiates them. -/
theorem seqAArch64_memory_of_conforms
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwRun → Prop)
    (hC2 : Conforms C Executes)
    (hB3a : BridgeRealizesObligation C.variant Executes)
    (hB3b : BridgeSinglePEObligation C.variant Executes)
    (hB3c : BridgeUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ x : HwRun, Executes x → x.singleThreaded →
      SinglePE.Sequential C.variant x.exec ∧ SeqAArch64Memory x := by
  intro x hx hst
  have _ := hB3a x hx
  rcases hC2 x hx with ⟨ex, ⟨hex, hwf⟩, hcons⟩
  subst hex
  rcases hB3b x hx hst with ⟨hsp⟩
  have hseq : SinglePE.Sequential C.variant x.exec :=
    SinglePE.singlePE_consistent_implies_sequential C.variant x.exec hsp hwf hcons
  have hsc : UserCycleSCRun x := hB3c x hseq
  exact ⟨hseq, hLinux x hx hst hsc⟩


/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, A1/A2)**:
    Generic trace conformance (`ConformsTrace C Executes`) + L1 T1 (`SinglePE`)
    + named OPEN trace obligations (`O-B3b`, `O-B3c`, `O-Linux`) imply a
    consistent, sequential realizing execution and `SeqAArch64Memory tr` for
    every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTrace
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTrace C Executes)
    (hB3b : BridgeTraceSinglePEObligation C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligation C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTrace C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

/-- **Consumer-First W1 Split Theorem over Observed Traces (`HwTrace`, V2)**:
    `ConformsTraceV2` (with `rf`-total `RealizesTraceV2`) + L1 T1 (`SinglePE`)
    + named OPEN obligations (`O-B3b` V2, `O-B3c` V2, `O-Linux`) imply a
    consistent, sequential `rf`-total realizing execution and
    `SeqAArch64Memory tr` for every single-threaded executed trace. -/
theorem seqAArch64_memory_of_conformsTraceV2
    (C : ChipMemConfig)
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop)
    (hC2 : ConformsTraceV2 C Executes)
    (hB3b : BridgeTraceSinglePEObligationV2 C.variant Executes)
    (hB3c : BridgeTraceUserSCRunObligationV2 C.variant UserCycleSCRun)
    (hLinux : LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory) :
    ∀ tr : HwTrace, Executes tr → tr.singleThreaded →
      (∃ ex : CandidateExec tr.carrier,
        RealizesTraceV2 C.variant tr ex ∧ SinglePE.Sequential C.variant ex) ∧
      SeqAArch64Memory tr := by
  intro tr htr hst
  rcases hC2 tr htr with ⟨ex, hreal, hcons⟩
  rcases hB3b tr ex htr hst hreal with ⟨hsp⟩
  have hwf : ex.WellFormed C.variant := hreal.1.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  have hsc : UserCycleSCRun tr := hB3c tr ex hreal hseq
  exact ⟨⟨ex, hreal, hseq⟩, hLinux tr htr hst hsc⟩

end
end IsaWitness.Std.MemModel.Conformance
