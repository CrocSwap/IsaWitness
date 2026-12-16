# O-Linux option B: scope (D1722, for Doug; no build)

Option B (`O-LINUX.md`): PROVE the cross-cycle memory chaining, and NAME only per-step atomicity
(kernel events and environment writes). This note gives the statements, what is proved and what is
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

`asTrace R` is single-agent by construction, because kernel and environment writes are placed in
the log as blocks between cycles. That placement IS the atomicity being named (below).

The generic C2 premise at run level goes in launch-1's interface (Conformance), stated over the
`HwTrace` the bridge produces:

    ConformsRunV2 C ExecutesRun := ∀ R, ExecutesRun R →
      ∃ ex, RealizesTraceV2 C.variant (toIface (asTrace R)) ex ∧ Cat.Consistent C.variant ex

It replaces the per-trace `LinuxTraceStepAtomicityObligation`, whose per-cycle shape cannot carry
`SeqAArch64Memory` (reviewer-2, `O-LINUX.md`).

## Theorems (proved)

    -- B-chain: each cycle observes the sequential memory at its position
    theorem obs_chain : RealizesTrace (asTrace R) ex → Cat.Consistent v ex →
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
and that each cycle's reads see the sequential memory. Neither needs a new premise; both come from
C2 at run level.

## What stays named, and its evidence class

| Named part | Statement | Evidence class |
|---|---|---|
| (b) kernel events | An exception entry up to the next `ERET` acts on user memory as ONE block of byte writes, placed between two user cycles (it is `HwStep.atomic .kernel`) | **source**: the user thread is suspended for the whole step (the SeqAArch64 row's evidence (2): `entry-common.c` el0_svc/el0_da, `fault.c`, signal frame). EL1 is outside the EL0 cat port under every option. |
| (c) environment writes | vvar/time page, rseq fields, AF/DBM and re-homing act as blocks of one aligned 8-byte word (or one content-preserving or zeroing step), placed between two user cycles | **source + measurement**: kernel seqlock writes with `smp_wmb`, vDSO reads with `dmb ishld`, probes 5a/5b; Arm ARM single-copy atomicity of aligned 64-bit accesses. A multi-word seqlock read whose order relies on the barrier protocol is named here, not proved (proving it is option C). |
| C2 at run level | `ConformsRunV2`: the run, linearized as above, is `Cat.Consistent` | **measurement**: hardware litmus campaign (`GB10-C2-LEDGER.md`: `litmus7` 7.59 on GB10, 374 tests, 512M executions, 0 forbidden), plus the cat port's 106/106 agreement with `herd7` (`VALIDATION-V2/M3.md`, port fidelity, not hardware). It is a stronger claim than per-cycle C2, because it spans cycles. |
| `HwISA` + `Side` | as in D1684 | as in D1684 |

## Pieces (≤60 min each; IsaWitness)

| # | Piece | Est. | Owner |
|---|---|---|---|
| B1 | `HwStep`, `HwRunTrace`, `runLog`, `asTrace`, `memAt`; prefix lemmas from `bytesOfLog_append` | 45 min | l6-prove (Bridge) |
| B2 | `ConformsRunV2`; retire or deprecate the per-trace O-Linux slot | 30 min | launch-1 (Interface), coordinated |
| B3 | `obs_chain`: B3c on `runLog`, restricted to cycle `i` (`Fin` offsets of a concatenation) | 60 min | l6-prove |
| B4 | `run_userCycleSCRun` + Release `seqAArch64_memory_of_run` | 45 min | l6-prove |
| | **Total** | **~3 h, 4 pieces** | reviewer-2 reviews B1, B3, B4 |

The OSWitness side (SCRun / SeqRunK from this) is in `TRUST-LINK-COST.md`.

## Dependencies
- B3 results: `obs_eq_replay`, `userCycleSCRun`, `ReadLogged`, `toIface`, all on main.
- OSWitness `SCRun` / `SeqRunK` (`Machine/MultiCore.lean`, `Deploy/Premise.lean`, both spine):
  read only, not changed.
- The Linux contract (`O.Event`, `KernelStep`, `EnvAtomicStep`): unchanged. They are what the
  named parts (b) and (c) are checked against on the OSWitness side.

## Risks
1. **B3 index arithmetic.** Restricting `obs_eq_replay` to one cycle's slice of a concatenated
   `bs` is the only real new proof. If `Fin` offsets fight back it splits into two pieces
   (+45 min). Mitigation: the existing `bReplay_take` / `bytesOfLog_append`.
2. **The `inst` counter.** `bytesOfLog` threads an instruction counter (`inst`), so cycle `i`'s
   bytes carry offset counters. The statement must use `bytesOfLog … (memAt R i) k₀ c₀` with
   computed offsets, or show that `rv` ignores them (it does: `rv` reads only `isWrite`/`val`).
3. **Run-level C2 is a stronger trust claim.** Litmus tests are short multi-instruction programs
   (MP, CoRR, CoWR, …), so the hardware campaign does exercise cross-instruction coherence, but
   only over litmus-sized windows; whole-program runs are an extrapolation. The ledger row must
   say so.
4. **(c) linearization.** If any environment effect is NOT one block (for example, a multi-word
   AF/DBM update interleaved with user reads), option B's named premise is false for it, and
   that effect needs option C.
