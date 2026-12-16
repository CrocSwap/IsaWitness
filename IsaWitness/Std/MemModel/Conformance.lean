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

## Run level: O-RunChain and O-OSAtomic (Doug D1724, option A)

The per-trace `LinuxTraceStepAtomicityObligation` (O-Linux) is quantified over ONE cycle trace,
so it cannot carry a run-level `SeqAArch64Memory` (reviewer-2, `docs/memmodel/O-LINUX.md`). It is
kept for compatibility. The run-level replacement is the generic carrier `HwRunTrace` (cycle traces
and atomic OS/environment steps with their byte writes), with O-Linux split per the
generic-over-OS rule:
* `RunChainObligation` (O-RunChain, generic, no OS content): each cycle starts from the memory the
  previous steps left (`memAt`). NAMED under option A; option B (`docs/memmodel/O-LINUX-B.md`)
  would prove it from multi-agent C2 + `BlocksAtBoundaries`.
* `OSAtomicObligation` (O-OSAtomic): every atomic step of an executed run satisfies the OS
  contract's step relation `StepOK` (a parameter; Linux: OSWitness `KernelStep ∨ EnvAtomicStep`).
  NAMED; the Linux instance's evidence is kernel source + probes 5a/5b.
The trace format supplies a cycle's start and end memory (`startMem`, `endMem`); for Sail-format
traces they are the trace memory and its replay (AX bridge).

* `O-RunChain` (Doug D1724, option A; `RunChainObligation`): each cycle of an executed run starts
  from the memory the previous steps left; equivalently, no external write lands inside a cycle
  relative to its reads. Evidence and the list of kernel/environment-written locations read at
  EL0: `docs/memmodel/GB10-C2-LEDGER.md` §5.
* `O-OSAtomic` (Doug D1724; `OSAtomicObligation StepOK`): every atomic step of an executed run
  satisfies the OS contract's `StepOK` (Linux: `KernelStep ∨ EnvAtomicStep`). Evidence: §5.
  In `Release.Export.MemModelRun.seqAArch64_memory_of_run`, both are restated, not proved; only
  the per-cycle `UserCycleSCRun` is proved.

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

/-- Who performs an atomic (non-cycle) step of a run: the OS on the thread's behalf (an exception
entry up to its return), or the environment (another agent: timer page, page-table flags, …). -/
inductive AtomicAgent where
  | os
  | env
  deriving DecidableEq

/-- One step of a run: a hardware cycle (its observed trace), or an atomic OS/environment step
with the bytes it writes. -/
inductive HwRunStep where
  | cycle (tr : HwTrace)
  | atomic (who : AtomicAgent) (writes : List (Addr × BitVec 8))

/-- A run as observed: the initial memory and its steps in order. -/
structure HwRunTrace where
  init : Addr → BitVec 8
  steps : List HwRunStep

/-- Apply byte writes to a memory, in order (later writes win). -/
def applyWrites (m : Addr → BitVec 8) (ws : List (Addr × BitVec 8)) : Addr → BitVec 8 :=
  ws.foldl (fun m w => fun a => if a = w.1 then w.2 else m a) m

/-- The memory after a step, given the memory before it; `endMem tr` is a cycle's end memory. -/
def stepMem (endMem : HwTrace → Addr → BitVec 8) (m : Addr → BitVec 8) :
    HwRunStep → Addr → BitVec 8
  | .cycle tr => endMem tr
  | .atomic _ ws => applyWrites m ws

/-- The sequential memory before step `i` of `R`. -/
def memAt (endMem : HwTrace → Addr → BitVec 8) (R : HwRunTrace) (i : Nat) : Addr → BitVec 8 :=
  (R.steps.take i).foldl (stepMem endMem) R.init

/-- **O-RunChain** (named under option A; generic, no OS content): in every executed run, each
cycle starts from the sequential memory the previous steps left. `startMem tr` is the memory the
trace `tr` starts from; `endMem tr` the memory it ends with. -/
def RunChainObligation (ExecutesRun : HwRunTrace → Prop)
    (startMem endMem : HwTrace → Addr → BitVec 8) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R → ∀ (i : Nat) (tr : HwTrace),
    R.steps[i]? = some (.cycle tr) → startMem tr = memAt endMem R i

/-- **O-OSAtomic** (named): in every executed run, every atomic step satisfies the OS contract's
step relation `StepOK R i` (Linux: OSWitness `KernelStep ∨ EnvAtomicStep`). -/
def OSAtomicObligation (ExecutesRun : HwRunTrace → Prop) (StepOK : HwRunTrace → Nat → Prop) :
    Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∀ (i : Nat) (who : AtomicAgent) (ws : List (Addr × BitVec 8)),
      R.steps[i]? = some (.atomic who ws) → StepOK R i

end
end IsaWitness.Std.MemModel.Conformance
