# O-Linux: what it says, why it is needed, and how it could be discharged (D1710, for Doug)

Status: OPEN obligation of the memory-model consumer theorem. This note informs a decision; it
does not make one.

## What it says

`Conformance.LinuxTraceStepAtomicityObligation Executes UserCycleSCRun SeqAArch64Memory`
(`Std/MemModel/Interface/Thread.lean`):

    ∀ tr, Executes tr → tr.singleThreaded → UserCycleSCRun tr → SeqAArch64Memory tr

In `Release.Export.MemModelC2.seqAArch64_memory_of_sail` (D1710 (1)), `UserCycleSCRun` is the
run-level `RunSC hw`. For the executed trace `tr = toIface x` of one hardware cycle, that means:
the Sail cycle `__TopLevel` from the hardware's initial state with `x.mem` is the hardware's run
(same result and final state up to the memory replay) and logs `x.log`.
`SeqAArch64Memory` is still the caller's predicate. In the theorem, conjunct 2 is exactly
`hLinux` at `RunSC`; nothing proves it from C2. Concretely, the intended instance is the memory
part of OSWitness's `Deploy.SeqAArch64` for the real run `x` (`OSWitness/Deploy/Premise.lean`,
`Machine/MultiCore.lean`):

    SeqAArch64Memory x :=
      ∃ k0 seq ks, LaunchK main x k0 ∧ SeqRunK main x k0 seq ks ∧
        (threadStates seq main).map userSide = (x.states main).map userSide

`SeqRunK` contains `SCRun real atomicOK x.init seq`. Its memory clauses are:
- the first step starts from `x.init`;
- `b.pre.mem = a.post.mem` for consecutive steps;
- each `.cycle` step is `SailCycleV42 st.pre st.post`, which fixes its memory effect;
- each `.atomic` step (`KernelStep` or `EnvAtomicStep`) changes only the bytes it declares as
  written.

The last line compares user-visible memory (and registers) after each of the thread's steps
with `x`'s. This predicate is about a run `x : RealRun`, not about one cycle trace, which is the
shape issue below. The current per-trace slot can carry at most its restriction to one cycle:
the cycle's start memory is the sequential memory at that point, and its `post` is the
`RunSC` result.

## Why it is needed

The bridge result is about ONE cycle. `SeqAArch64` is about a whole run. Three things lie between
them, and the cat model (EL0 `aarch64.cat`, one agent) says nothing about any of them:

1. **Chaining.** Cycle `i+1` starts from the memory cycle `i` left, after any kernel or
   environment step in between (`SCRun`'s `b.pre.mem = a.post.mem`). Each `HwTrace` has its own
   `mem`, and nothing yet relates consecutive traces.
2. **Kernel events.** An exception entry up to the next `ERET` is a single `KernelStep`. It runs
   at EL1 and is outside the EL0 cat port and outside `HwISA`'s cycle.
3. **Environment effects.** vvar/time-page updates, AF/DBM, rseq fields and re-homing are written
   by ANOTHER agent (a kernel thread on another CPU, or the walker). A cycle reading such a byte
   is not single-agent, so `ConformsTraceV2` is not claimed for it (reviewer-2 LOW-1 scope).
   `EnvAtomicStep`'s word granularity (DRAFT 5b) is what lets such a read be placed before or
   after the environment step.

## Shape issue (to fix whichever option is chosen)

As stated, O-Linux is quantified per trace (`tr` = one cycle). A run-level `SeqAArch64Memory`
cannot follow from one cycle's `UserCycleSCRun`. The obligation needs a run-level carrier: a
sequence of cycle traces with interleaved kernel and environment steps, plus a hypothesis over
all of its cycles. Under any option below, launch-1's interface would gain a `HwRunTrace` (list
of steps) and O-Linux would be stated over it.

## Options (Doug decides)

| | What becomes trusted | Evidence class | Proof cost |
|---|---|---|---|
| **A. Name it** | O-Linux as a ledgered premise: kernel events and environment effects are atomic steps at the stated granularity, and consecutive cycles share memory | source (kernel entry/exit, vvar seqlock, rseq) + measurement (probes 5a/5b) | none beyond the carrier fix; ~1 piece of docs and ledger |
| **B. Prove chaining, name atomicity** | only per-step atomicity (`KernelStep`, `EnvAtomicStep` granularity) | proof (chaining: per-cycle `RunSC` + atomic steps ⇒ `SeqRunK`) + source/measurement for the residual | ~4–6 pieces (`HwRunTrace`, the chaining theorem, an instance in OSWitness) |
| **C. Model the environment** | a multi-agent C2 (environment agent as a second cat thread) + a race-freedom property of the environment protocol | proof over the cat model (`DRFSC`) + C2 litmus validation | large: needs sm single-copy atomicity (OPEN) and the multi-agent bridge; ~10+ pieces |

Kernel events (item 2) stay named under every option: EL1 is outside the EL0 cat port.
Recommendation request: A now, with B as the next step if trust reduction is wanted. C only if
multi-thread deployments come into scope.
