# O-Linux option B: scope (D1722, for Doug; no build)

Option B (`O-LINUX.md`): PROVE the cross-cycle memory chaining, and NAME only per-step atomicity
(kernel events and environment writes).

**Status (Doug D1724): option A now; this note is kept current as the scope of B.**

**Generic names (the generic-over-OS rule).** O-Linux splits into two parts:
- **O-RunChain** (`Conformance.RunChainObligation`): generic, with no OS content. Across a run,
  each step starts from the memory the previous step left: for a cycle, the replay of its log;
  for an atomic step, its declared writes applied. It is NAMED under A and PROVED under B
  (`linearize`, `obs_chain`), from multi-agent C2 + `BlocksAtBoundaries`.
- **O-OSAtomic** (`Conformance.OSAtomicObligation StepOK`): every atomic OS or environment step
  satisfies the OS contract's step relation `StepOK`, which is a parameter. It is NAMED under both
  options. Linux is the instance: `StepOK := KernelStep ∨ EnvAtomicStep` (OSWitness), with
  evidence from kernel source and probes 5a/5b. Under B, the block-position part of
  `BlocksAtBoundaries` is O-OSAtomic's memory content.

"O-Linux" is then the Linux instance of the pair. This note gives the statements, what is proved and what is
named, the pieces, the dependencies and the risks.

## Measured inputs
- **Concatenated logs are already handled.** `bytesOfLog_append` (ExecRead) and `bReplay_append`
  / `GoodFrom.append` (ExecVal) exist, so a run log made of concatenated cycle logs needs no new
  byte machinery.
- **B3c already works on a whole log.** `obs_eq_replay` holds for one log of any length, so
  chaining reduces to restricting it to the part of the run log that belongs to one cycle.
- **Pace.** B3 pieces 1–7 and D1710 each landed in 25–50 min, with module builds of 2–8 s
  (`land-store/times.tsv`).

## The run-level carrier (Sail format, in `Bridge`)

    inductive Agent | kernel | env
    inductive HwStep
      | cycle  (log : List Event) (obs : List (Option (BitVec 8)))   -- one Sail cycle, observed bytes
      | atomic (who : Agent) (writes : List (Addr × BitVec 8))       -- a step's net byte writes
    structure HwRunTrace where
      init  : Mem
      steps : List HwStep

    runLog R  -- cycle logs, with each atomic step as size-1 explicit writes, in step order
    asTrace R : HwTrace := ⟨runLog R, R.init, obs of the cycles in order, True⟩
    memAt R i : Mem := replayWrites (runLog ⟨R.init, R.steps.take i⟩) R.init

`asTrace R` is the LINEARIZED single-thread view: kernel and environment writes appear as the
thread's own writes between cycles. It is a proof device, NOT what C2 is stated over.

**Revised after reviewer-2's MED-1.** C2 over `asTrace R` would already say that memory evolves
exactly by the linearized blocks, so it would contain (b), (c) and the chaining, and "proving"
the chaining from it would prove nothing. Its evidence would not fit either: the litmus7 campaign
measures real multi-agent executions, not a serialization in which another CPU's writes are the
user thread's own po-earlier writes. So the premises are split:

    -- C2 at run level, over the user thread's OWN events (thread 0) plus the external writes
    -- as events of other agents (thread ≠ 0), i.e. what the hardware execution really is
    ConformsRunV2 C ExecutesRun := ∀ R, ExecutesRun R →
      ∃ ex, RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex

    -- (b)+(c): every external write sits at a cycle boundary. This says only WHERE w sits, as
    -- ORDERING edges against user events, never what a user read returns (reviewer-2):
    -- there is k(w) (the boundary of the atomic step that carries w) such that
    --   every user event of a cycle < k(w) is ordered before w   (e →ob w), and
    --   w is ordered before every user event of a cycle ≥ k(w)   (w →ob e)
    -- (on hardware: the exception entry and ERET context synchronization, and the kernel's DSB,
    -- for kernel writes; the seqlock barriers for environment writes)
    BlocksAtBoundaries R ex : Prop

`linearize` must then genuinely use the cat axioms of the multi-agent `ex`: `external`
(acyclic `ob`), `coRW`/`coWM` and `co_total_same_loc`. These give that a user read after k(w)
cannot read a co-predecessor of w, and that w is co-placed between the cycles' writes. If
`linearize` only unfolded `BlocksAtBoundaries`, the premise would have re-absorbed the
linearization (reviewer-2's guard, checked at B2).

`RealizesRunV2` is `RealizesTraceV2` for a carrier with the user's byte events (tid 0) and the
blocks' byte writes (tid of their agent). It goes in launch-1's interface and replaces the
per-trace `LinuxTraceStepAtomicityObligation`, whose per-cycle shape cannot carry
`SeqAArch64Memory` (`O-LINUX.md`).

## Theorems (proved)

    -- B-lin: the real execution and the block premise give a consistent linearized execution
    theorem linearize : RealizesRunV2 v R ex → Cat.Consistent v ex → BlocksAtBoundaries R ex →
        ∃ ex', RealizesTrace (asTrace R) ex' ∧ (coRW and coWM of ex')
    -- (the user's own coherence comes from Consistent via coRW/coWM/co_total, as in B3c;
    --  the external writes' positions come from BlocksAtBoundaries)

    -- B-chain: each cycle observes the sequential memory at its position
    theorem obs_chain : RealizesTrace (asTrace R) ex → (coRW and coWM of ex) →
        Covered/InRange (runLog R) → R.steps[i]? = some (.cycle log obs) →
        (bytesOfLog armCls log (memAt R i) 0 0).map rv = obs

    -- B-run: with HwISA per cycle and ReadLogged, every cycle is the Sail run from memAt R i,
    -- and the memory chains
    theorem run_userCycleSCRun : … → (∀ i, cycle i → HwISA p (cycleTrace R i) (s0 i) (m' i)) →
        ∀ i, R.steps[i]? = some (.cycle log obs) →
          p {s0 i with mem := memAt R i} = withMem (memAt R (i+1)) (p {s0 i with mem := m' i}) ∧
          newEvents {s0 i with mem := memAt R i} (p …) = log
    -- with memAt R (i+1) = replayWrites log (memAt R i) for a cycle, and
    -- memAt R (i+1) = writes applied to memAt R i for an atomic step (both by definition)

    -- Release composition, replacing seqAArch64_memory_of_sail's per-trace hLinux
    theorem seqAArch64_memory_of_run : ConformsRunV2 C ExecutesRun → HwISA per cycle →
        Covered/InRange → ∀ R, ExecutesRun R → (∀ i, cycle-step i is RunSC at memAt R i)

Proved here: SCRun's memory threading (`b.pre.mem = a.post.mem`) across cycles and atomic steps,
and that each cycle's reads see the sequential memory. They follow from the multi-agent C2 (the
user's own coherence) plus `BlocksAtBoundaries` (where the external writes sit). Only the latter
is named; the user-side coherence across cycles is proved, which is what B buys over A.

## What stays named, and its evidence class

| Named part | Statement | Evidence class |
|---|---|---|
| (b) kernel events | An exception entry up to the next `ERET` acts on user memory as ONE block of byte writes at a cycle boundary (`BlocksAtBoundaries` for agent `kernel`) | **source**: the user thread is suspended for the whole step (the SeqAArch64 row's evidence (2): `entry-common.c` el0_svc/el0_da, `fault.c`, signal frame). EL1 is outside the EL0 cat port under every option. |
| (c) environment writes | vvar/time page, rseq fields, AF/DBM and re-homing act as blocks of one aligned 8-byte word (or one content-preserving or zeroing step) at a cycle boundary (`BlocksAtBoundaries` for agent `env`) | **source + measurement**: kernel seqlock writes with `smp_wmb`, vDSO reads with `dmb ishld`, probes 5a/5b; Arm ARM single-copy atomicity of aligned 64-bit accesses. A multi-word seqlock read whose order relies on the barrier protocol is named here, not proved (proving it is option C). |
| C2 at run level | `ConformsRunV2`: the real multi-agent execution (user events + external writes as other agents' events) is `Cat.Consistent` | **measurement**: hardware litmus campaign (`GB10-C2-LEDGER.md`: `litmus7` 7.59 on GB10, 374 tests, 512M executions, 0 forbidden), plus the cat port's 106/106 agreement with `herd7` (`VALIDATION-V2/M3.md`, port fidelity, not hardware). It is a stronger claim than per-cycle C2, because it spans cycles. |
| `HwISA` + `Side` | as in D1684 | as in D1684 |

## Pieces (≤60 min each; IsaWitness)

| # | Piece | Est. | Owner |
|---|---|---|---|
| B1 | `HwStep`, `HwRunTrace`, `runLog`, `asTrace`, `memAt`; prefix lemmas from `bytesOfLog_append` | 45 min | l6-prove (Bridge) |
| B2 | `RealizesRunV2`, `ConformsRunV2` (multi-agent carrier), `BlocksAtBoundaries`; retire the per-trace O-Linux slot | 45 min | launch-1 (Interface), coordinated |
| B3 | `linearize` (part 1): the carrier map to `asTrace R`; `rf`/`co` transport | 60 min | l6-prove |
| B4 | `linearize` (part 2): `coRW`/`coWM` of the linearized execution from `Consistent` + `BlocksAtBoundaries` | 60 min | l6-prove |
| B5 | `obs_chain`: B3c on `runLog`, restricted to cycle `i` (`Fin` offsets of a concatenation) | 60 min | l6-prove |
| B6 | `run_userCycleSCRun` + Release `seqAArch64_memory_of_run` | 45 min | l6-prove |
| | **Total** | **~4.5 h, 6 pieces** | reviewer-2 reviews B2–B6 |

The OSWitness side (SCRun / SeqRunK from this) is in `TRUST-LINK-COST.md`.

## Dependencies
- B3 results: `obs_eq_replay`, `userCycleSCRun`, `ReadLogged`, `toIface`, all on main.
- OSWitness `SCRun` / `SeqRunK` (`Machine/MultiCore.lean`, `Deploy/Premise.lean`, both spine):
  read only, not changed.
- The Linux contract (`O.Event`, `KernelStep`, `EnvAtomicStep`): unchanged. They are what the
  named parts (b) and (c) are checked against on the OSWitness side.

## Risks
1. **B5 index arithmetic.** Restricting `obs_eq_replay` to one cycle's slice of a concatenated
   `bs` is the only real new proof. If `Fin` offsets fight back it splits into two pieces
   (+45 min). Mitigation: the existing `bReplay_take` / `bytesOfLog_append`.
2. **The `inst` counter.** `bytesOfLog` threads an instruction counter (`inst`), so cycle `i`'s
   bytes carry offset counters. The statement must use `bytesOfLog … (memAt R i) k₀ c₀` with
   computed offsets, or show that `rv` ignores them (it does: `rv` reads only `isWrite`/`val`).
3. **Run-level C2 is a stronger trust claim.** Litmus tests are short multi-instruction programs
   (MP, CoRR, CoWR, …), so the hardware campaign does exercise cross-instruction coherence, but
   only over litmus-sized windows; whole-program runs are an extrapolation. The ledger row must
   say so.
4. **`linearize` is the new real proof (B3/B4).** The argument across agents uses the
   `external` axiom (acyclic `ob`) on the `BlocksAtBoundaries` edges, plus `coRW`/`coWM` and
   `co_total_same_loc`, not `SinglePE` (which needs one thread). Reasoning about `ob` (a
   composite relation in the cat port) is new for this lane and may add a piece (+60 min).
5. **(c) linearization.** If any environment effect is NOT one block (for example, a multi-word
   AF/DBM update interleaved with user reads), option B's named premise is false for it, and
   that effect needs option C.
