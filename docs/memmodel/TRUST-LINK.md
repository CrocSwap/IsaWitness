# What the memory-model result justifies in OSWitness's `Trust` (D1710, for Doug)

## The pieces of `Trust`

`Trust D main := ∀ x, D.Executes x → SeqAArch64 main x` (OSWitness `Deploy/Premise.lean`, D1583).
With `ExecSingleThread` (D1585), `SeqAArch64` says: one sequential run `SeqRunK` reproduces `x`.
That run is an `SCRun` of
- whole Sail cycles (`SailCycleV42 st.pre st.post`, i.e. `__TopLevel` from `resetSeeV42 st.pre`
  returns `.ok () st.post`),
- kernel events (`KernelStep`) and environment effects (`EnvAtomicStep`),
with memory threaded from step to step. Its ledger row (`premises.tsv`, `SeqAArch64`) gives two
pieces of evidence:
- (1) the Arm ARM B2 reading that one PE observes its own accesses in program order, so whole
  Sail cycles in program order are the PE's behaviour;
- (2) Linux source for kernel-step atomicity.

## What the memory-model result justifies

`Release.Export.MemModelC2.seqAArch64_memory_of_sail` (main 78ef08375e2) proves, for each
executed single-agent cycle trace, that the Sail cycle from the hardware's initial state, with
the trace's memory, IS the hardware's run (result and final state up to the memory replay, and
the same log). It assumes:
- `ConformsTraceV2`: the hardware's observed reads come from a `Cat.Consistent` execution of
  `aarch64.cat`. Its evidence is the hardware litmus campaign (`GB10-C2-LEDGER.md`: `litmus7` 7.59 on GB10, 374 tests, 512M executions, 0 forbidden), plus the cat port's 106/106 agreement with `herd7` (`VALIDATION-V2/M3.md`, port fidelity, not hardware);
- `HwISA` (D1684): the core computes Sail's semantics given the bytes it read.

Mapped onto `Trust`:

| Part of `Trust` | Justified? |
|---|---|
| `SailCycleV42` per cycle, memory part (each read sees the latest program-order write or the initial memory; no stale, forwarded-from-the-future or reordered values) | **Yes.** It replaces evidence (1), an informal Arm ARM reading, with a proof from `aarch64.cat` + C2. |
| `SailCycleV42` per cycle, ISA part (the core computes `__TopLevel`) | **No.** It is `HwISA`, still trusted (D1684), now named separately. |
| `SCRun` memory threading between steps; `KernelStep`; `EnvAtomicStep` | **No.** This is O-Linux (see `O-LINUX.md`). |
| `ExecSingleThread` | **No.** It is an input: C2 over these traces is claimed only for single-agent runs. |
| `Side` (ifetch and walks read the trace's memory) | **No.** Named with `HwISA`; no SMC/CMC without IC + ISB; no stale TLB. |

So `Trust` would split into three parts. The `SeqAArch64` row would keep evidence (2) and lose
evidence (1).
- **Proved:** single-PE memory coherence per cycle.
- **Named premises:** `HwISA`, C2, `ExecSingleThread`.
- **Open:** O-Linux.

## What a formal link looks like

It lives in **OSWitness** and imports IsaWitness's `Release` export. IsaWitness never imports
OSWitness, and there is no OSWitness → program inversion: the link reads the real run's own
records.
1. **Projection, a new deployment-observation premise.**
   `cycleTrace : RealRun → Nat → Option Bridge.HwTrace` and `cycleInit : … → St × Mem` give, for
   cycle `i` of `x`, its Sail log, start memory and observed bytes. `Executes' tr := ∃ x i,
   D.Executes x ∧ cycleTrace x i = some (fromIface tr)`. C2 is then stated for `Executes'`.
2. **Theorem shape.**

       theorem sailCycle_of_memmodel : ConformsTraceV2 C Executes' → SailFormat Executes' →
         (∀ x i, HwISA … (cycleTrace x i) (cycleInit x i)) → Covered/InRange →
         (∀ x i, the hardware result of cycle i is `.ok ()` and x.states records its final state) →
         ∀ x, D.Executes x → ∀ i, cycle step i of x satisfies SailCycleV42 st.pre st.post

   `st.pre` is `{cycleInit x i with mem := trace mem}`, and `resetSeeV42` is folded into `s0`.
3. **Then `Trust` becomes** `ExecSingleThread → HwISA → C2 → O-Linux → Trust`. The OSWitness
   end-to-end statements keep their shape and change only their premise set (`PREMISES`).

## Cost

- Projection and `Executes'`: about 2 pieces (OSWitness).
- `sailCycle_of_memmodel`, including the `.ok` / `resetSeeV42` alignment: about 2 pieces.
- Ledger and `PREMISES` rework, with OSWitness and burn review: about 1 piece.
- **Total: about 5 pieces (~5 h) without O-Linux.** Adding O-Linux option B (chaining) adds
  about 4–6 pieces and makes `SCRun`'s memory threading proved rather than trusted.
- Risk: the projection premise (1) is new trust. Its evidence would be the deployment's
  recording or measurement method, so its acceptance is Doug's call.
