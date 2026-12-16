# Memory option B, full path: O-RunChain provable, O-OSAtomic transported (D1772(5), for Doug)

Docs only; no build. It builds on `O-LINUX.md` (the options), `O-LINUX-B.md` (the IsaWitness
pieces B1–B6) and `TRUST-LINK-COST.md` (the OSWitness side). Status today: option A (Doug D1724).
O-RunChain and O-OSAtomic are both NAMED and restated in `Release.Export.MemModelRun`.

## What option B can and cannot prove

| Obligation | Under B | Why |
|---|---|---|
| **O-RunChain** (`Conformance.RunChainObligation`): each cycle starts from `memAt R i` | **PROVABLE** (planned: B3–B6, `linearize` + `obs_chain`) | Discharged FROM `ConformsRunV2` + `BlocksAtBoundaries` (named premises): the run-level C2 (`ConformsRunV2`, the user's own coherence across cycles via `coRW`/`coWM`/`co_total`) plus `BlocksAtBoundaries` (where external writes sit). O-RunChain is replaced by these two named premises rather than discharged outright. |
| **O-OSAtomic** (`Conformance.OSAtomicObligation StepOK`), Linux `StepOK := KernelStep ∨ EnvAtomicStep` | **NOT provable; it is transported.** It becomes the OSWitness premises `KernelSteps` / `EnvSteps` (TRUST-LINK-COST), with the same evidence. | It is a claim about the REAL run's atomic steps (what the kernel and the environment did). OSWitness's Linux contracts (`KernelStep`, `EnvAtomicStep`, `O.Event`) are the specification such a step is checked against, not evidence that it meets it. Deriving it from `SeqAArch64`/`Trust` would be circular, since `trust_of_memmodel` derives `Trust`. What IS proved: the `HwRunTrace`-level `StepOK R i` follows from `KernelSteps`/`EnvSteps` through the projection `RunTraceOf` (a transport lemma). |

So "prove O-RunChain/O-OSAtomic from OSWitness's Linux contracts" is achievable for O-RunChain
(discharged FROM the named premises `ConformsRunV2` + `BlocksAtBoundaries`).
For O-OSAtomic it means: state it once, at the OSWitness level, as the Linux contract instance
(`KernelSteps`, `EnvSteps`), and derive the IsaWitness-level obligation from that. Under B the
memory-position part of `BlocksAtBoundaries` IS O-OSAtomic's memory content (O-LINUX-B), so
these two named facts must be ledgered together and not double-counted.

## Pieces (≤60 min each)

| # | Repo | Piece | Est. | Notes |
|---|---|---|---|---|
| B1 | IsaWitness | `HwStep`, `HwRunTrace`, `runLog`, `asTrace`, `memAt`; prefix lemmas | 45 min | O-LINUX-B. The generic `Conformance.HwRunTrace` already exists (main 81bcee9fa2c); B1 adds the Sail-format view and its agreement with it. |
| B2 | IsaWitness (interface, launch-1) | `RealizesRunV2`, `ConformsRunV2`, `BlocksAtBoundaries`; retire the per-trace O-Linux slot | 45 min | Interface: launch-1 + reviewer-2 |
| B3 | IsaWitness | `linearize` 1: carrier map, `rf`/`co` transport | 60 min | |
| B4 | IsaWitness | `linearize` 2: `coRW`/`coWM` from `Consistent` + `BlocksAtBoundaries` (`ob` acyclicity) | 60 min (+60 risk) | new `ob` reasoning |
| B5 | IsaWitness | `obs_chain`: B3c on `runLog`, restricted to cycle `i` | 60 min (+45 risk) | `Fin` offsets |
| B6 | IsaWitness | `run_userCycleSCRun`; Release `seqAArch64_memory_of_run` with O-RunChain discharged FROM `ConformsRunV2` + `BlocksAtBoundaries` (named premises) | 45 min | replaces the restated `hchain` |
| B7 | IsaWitness | vvar seqlock pass carve-out (D1738 (a)): `BlocksAtBoundaries` stated for cycles outside the vDSO seqlock read sections (anchored to pinned vDSO build-id + section offsets); the pass-level premise for inside them; GB10 `TCR_EL1.HA` flag-only env descriptor writes (`TakenInv FlagsOnly` / `ReadDescDisjoint` style); liveness check of x4–x11 after the retry loop | 60–90 min | see risks 2 & 6 |
| O1 | OSWitness | Repin IsaWitness (`lake-manifest.json` + `ISAWITNESS_PIN` in hash-locked `tools/gates.py`) and fix any breakage | 30 min + breakage | re-freeze: **Doug** (approved at D1722, parked at D1724) |
| O2 | OSWitness | `Deploy/V1MemLink.lean`: `RunTraceOf`, `ProjectRun` (new premise) | 60 min | non-spine module |
| O3 | OSWitness | transport: `KernelSteps`/`EnvSteps` ⇒ `OSAtomicObligation (KernelStep ∨ EnvAtomicStep)` at the projected run | 45 min | the "O-OSAtomic from Linux contracts" lemma |
| O4 | OSWitness | `trust_of_memmodel` (SCRun/SeqRunK from B6 + O3; `.ok` from `UserReadyCycle` per S3) | 2 × 60 min | TRUST-LINK-COST |
| O5 | both | Ledger: `premises.tsv` rows (HwISA, ConformsRunV2, ProjectRun, BlocksAtBoundaries, KernelSteps, EnvSteps, pinned vDSO build-id + section offsets for B7, `TCR_EL1.HA` flag-only env descriptor writes), `PREMISES` set, GB10-C2-LEDGER §5 update; burn review | 60 min | |

**Full path: 14 pieces, about 12.5 h nominal, 15–16 h with the listed risks.** That is IsaWitness
B1–B7 ≈ 6.3 h (+1.75 h risk) and OSWitness O1–O5 ≈ 5.6 h (+ repin breakage). The two sides can
run in parallel after B2 (interface) and O1 (repin). The critical path is B2 → B3 → B4 → B5 →
B6 → O4 (~5.5 h).

## Doug decisions on the path
1. **Unpark the repin** (O1; a re-freeze, D1722/D1724).
2. **`ConformsRunV2` replaces per-cycle C2.** This is a STRONGER claim: run-level, multi-agent,
   extrapolated from litmus-sized windows. Option B removes the named O-RunChain but adds
   `ConformsRunV2` + `BlocksAtBoundaries` (named premises). Whether that is a net trust reduction
   is a judgement for Doug; the ledger row must say so.
3. **`ProjectRun`** is new trust (a step decomposition of the real run; evidence: definition of
   execution + kernel source).
4. **D1738 (a) at Trust unpark**: the vvar pass-level premise (B7), anchored to pinned vDSO
   build-id + section offsets.

## Risks
1. **O-OSAtomic overclaim.** Calling it "proved" under B would be false. It is a named premise
   under every option, with kernel source + probes 5a/5b as evidence. Mitigation: the O3 lemma's
   name and docstring say "transport", and the ledger keeps `KernelSteps`/`EnvSteps` as NAMED.
2. **vvar LDP race (GB10-C2-LEDGER §5).** The pinned vDSO reads vvar data with LDP inside the
   seqlock section. An environment write can land between an LDP's halves, so
   `BlocksAtBoundaries` (like O-RunChain) is FALSE for those cycles. B can discharge O-RunChain
   (from `ConformsRunV2` + `BlocksAtBoundaries`) only outside the seqlock read sections (PC range
   anchored to pinned vDSO build-id + section offsets). Inside them it needs the pass-level
   premise (D1738 (a); B7), or option C. If the carve-out does not compose with `obs_chain`'s
   per-cycle statement, B7 grows by a piece.
3. **Repin breakage (O1).** OSWitness pins IsaWitness 141+ commits back (`d7e620354be`), before
   the bridge and before the Phase C module moves. API drift is unmeasured. Mitigation: a dry-run
   build of OSWitness against current main before committing to the estimate (≈30 min, read-only).
4. **`linearize` (B3/B4)** is the only genuinely new proof: `ob` reasoning across agents
   (O-LINUX-B risk 4).
5. **B5 index arithmetic** (O-LINUX-B risk 1).
6. **Environment descriptor writes (hardware AF/DBM, `TCR_EL1.HA`/`HD`).** On GB10, Linux enables
   hardware AF (`TCR_EL1.HA`) and ages AF on resident pages mid-run, so env-side flag-only
   descriptor writes are the normal case (not a corner case). The B-path must model them as
   flag-only (`TakenInv FlagsOnly` / `ReadDescDisjoint` style) rather than assuming AF stable;
   non-flag-only multi-word env effects interleaved with user reads go to option C (O-LINUX-B
   risk 5).
7. **Spine.** Everything new on the OSWitness side is non-spine (`Deploy/V1*`). `Trust` keeps its
   definition, and only its derivation changes. No spine file changes, so no spine re-lock beyond
   the repin's `gates.py`.

## Recommendation
Take the cheapest information first: the O1 dry-run (read-only, ≈30 min) and a B7 statement
sketch with reviewer-2. Those two size the only unbounded risks (2 and 3). Then decide B vs A
at Trust unpark, with Doug decisions 2–4 above.
