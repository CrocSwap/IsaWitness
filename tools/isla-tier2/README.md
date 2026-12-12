# tools/isla-tier2: Isla tier-2 differential harness (R3b)

This harness compares the IsaWitness Lean model against Isla's symbolic execution of the same Sail sources, one instruction at a time. It covers 771 forms × 5 oracles. Results are in `evidence/isla-tier2/`.

The runner is a Lean program run interpreted against the model's oleans (`lean --run`). It is not a default build target, and nothing here is imported by the library.

## What is compared

For each case (one instruction word plus initial GPRs, SP, PC and NZCV), both sides run one step from the same register profile:

| Field | Lean | Isla |
|---|---|---|
| outcome | `ok` / `exception` (any Sail error after the step) | `sharedisa_res` (the transport catches every Sail exception into one result bit) |
| x0–x30, SP_EL0, PC, NZCV | final state | last write in the path segment (seed if unwritten) |
| memory events | `SequentialState.events` (reads, writes with values, in order) | `read-mem` / `write-mem` |
| PSTATE.EL, PSTATE.BTYPE | final state | last PSTATE write |
| ESR/ELR/FAR/SPSR_EL1..3 | final value and changed-vs-start | last write, or null |

The exception-state rule:
- a register Isla wrote must equal Lean's final value;
- a register Isla did not write must be unchanged in Lean.

These fields are compared for `ok` and `exception` outcomes alike.

**Unchecked, per field:** the Sail exception kind (`Undefined`, `ExceptionTaken`, `See:…`). It is recorded on the Lean side (`kind`) only, because the Isla batch transport reduces every exception to one bit. The kind is pinned architecturally anyway: the target EL, the vector PC and ESR (whose EC field encodes the exception class) are all compared.

## Classes and C29

The comparator (`compare.py`) assigns each case one of these classes:
- `match`
- `exception-match`
- `mismatch:outcome`
- `mismatch:value`
- `partial:{symbolic, multipath, isla-failed, isla-timeout, protocol-error}`
- `missing`

Partial cases are then settled under **C29** (boss repo `docs/exceptions-register.md:56`):

> a case matches iff, for every choice value, Lean (choice forced) equals Isla (same choice forced), covering every value the spec allows.

- `c29.py` handles symbolic register results whose only free variables are spec choices, for example `result = undefined` followed by setting every bit (RBIT/REV). z3 must prove UNSAT for `(path asserts) ∧ v ≠ lean` over every free variable. Every other field must also be equal.
- `c29mp.py` handles multipath cases that come from the exclusive-monitor choices. The same three choice points exist on both sides:
  - Isla splice free variables: local pass, global pass and status, at `sharedisa_isla_splice.sail` lines 30, 35 and 39.
  - Lean `undefined` draws at `occLabel` sites 1680 (`IsExclusiveLocal`), 1679 (`IsExclusiveGlobal`) and 2887 (`ExclusiveMonitorsStatus`).
  - For each of the 8 assignments, Lean runs with those sites forced (`Runner.lean CASES force 1680=a,1679=b,2887=c`). Every Isla path that is feasible under the assignment must equal that run: z3 checks X0–X30 and memory writes, and the remaining fields are compared concretely. At least one Isla path must be feasible for each assignment.
- `c29unk.py` handles exception-state registers that are architecturally UNKNOWN (FAR_ELx on BRK/SVC/WFE/WFI).
  - Isla side: the register's value is exactly a free `__UNKNOWN_bits` variable (prelude.sail:338) that appears only in its declaration and the write. Isla is therefore the identity on an unconstrained variable, so every value is allowed. This is the reason the case matches.
  - Lean side: the draw is at site 6 (`__UNKNOWN_bits`). Forcing site 6 to 0, 0x123456789abcdef0 and 2^64−1 gives the register = the forced value, with every other field equal to Isla. This confirms the register follows the choice.
  - UNKNOWN registers that are fully overwritten (for example ESR from `ConditionSyndrome`'s `syndrome = undefined`) are proved by `c29.py` with z3 instead.
- Negative controls, run each time:
  - Lean values shifted by +1 must give SAT (c29);
  - swapped forced runs must give mismatch (c29mp).

## Profiles

The Lean model's initial state and Isla's configuration differ. Every claim names its profile.

- **Profile A: Isla TOML on both sides.** `config/armv9p4-7d05816.toml` is the historical Isla config.
  - Its `[registers.defaults]` and then `[registers.reset]` are written on the Lean side, in Isla's order.
  - Then the feature profile (FEAT_EL0..3, AA64EL0..3, FP, AdvSIMD on; every other FEAT off) and the per-case `-R` seeds (`isla/seeds.py`) are applied on both sides.
- **Profile B: Lean initialState on both sides.** `config/armv9p4-lean-init.toml` (made by `mk_profile_b.py`) sets every register whose TOML value differs from the Lean model's `initialState` to the Lean value. The Lean side writes no TOML registers. The feature profile and seeds are the same as in A.

The 42 registers that differ between the TOML (defaults, then reset) and Lean `initialState`, from `InitDiff.lean`. Integers in the profile A column are shown in decimal. HCR_EL2, SCR_EL3 and SCTLR_EL1 are also set by the per-case seeds, identically on both sides:

| Register | Isla TOML (profile A) | Lean initialState (profile B) |
|---|---|---|
| `__CNTControlBase` | 0 | 0x00000016200000#56 |
| `__supported_pa_size` | 52 | 56 |
| `__supported_va_size` | 52 | 56 |
| `HCR_EL2` | 2147483648 | 0x0000000000000000#64 |
| `SCR_EL3` | 1025 | 0x0000000000000000#64 |
| `CFG_RVBAR` | 271581184 | 0x0000000000000000#64 |
| `v8Ap2_IMPLEMENTED` | false | true |
| `v8Ap3_IMPLEMENTED` | false | true |
| `v8Ap4_IMPLEMENTED` | false | true |
| `v8Ap5_IMPLEMENTED` | false | true |
| `v8Ap6_IMPLEMENTED` | false | true |
| `v8Ap7_IMPLEMENTED` | false | true |
| `v8Ap8_IMPLEMENTED` | false | true |
| `v8Ap9_IMPLEMENTED` | false | true |
| `v9Ap0_IMPLEMENTED` | false | true |
| `v9Ap1_IMPLEMENTED` | false | true |
| `v9Ap2_IMPLEMENTED` | false | true |
| `v9Ap3_IMPLEMENTED` | false | true |
| `v9Ap4_IMPLEMENTED` | false | true |
| `__mte_implemented` | 0 | 0x2#4 |
| `FEAT_BRBEv1p1_IMPLEMENTED` | false | true |
| `FEAT_RME_IMPLEMENTED` | false | true |
| `FEAT_BRBE_IMPLEMENTED` | false | true |
| `FEAT_SME_IMPLEMENTED` | false | true |
| `FEAT_MPAM_IMPLEMENTED` | false | true |
| `FEAT_SM4_IMPLEMENTED` | false | true |
| `FEAT_SM3_IMPLEMENTED` | false | true |
| `FEAT_SHA512_IMPLEMENTED` | false | true |
| `FEAT_SHA3_IMPLEMENTED` | false | true |
| `FEAT_DoPD_IMPLEMENTED` | false | true |
| `FEAT_TME_IMPLEMENTED` | false | true |
| `FEAT_SPE_IMPLEMENTED` | false | true |
| `FEAT_SPEv1p1_IMPLEMENTED` | false | true |
| `FEAT_SPEv1p2_IMPLEMENTED` | false | true |
| `FEAT_SPEv1p3_IMPLEMENTED` | false | true |
| `FEAT_SPEv1p4_IMPLEMENTED` | false | true |
| `FEAT_PMUv3_IMPLEMENTED` | false | true |
| `FEAT_LSE2_IMPLEMENTED` | false | true |
| `FEAT_BTI_IMPLEMENTED` | false | true |
| `FEAT_MTE_IMPLEMENTED` | false | true |
| `FEAT_MTE2_IMPLEMENTED` | false | true |
| `SCTLR_EL1` | 67109376 | 0x0000000000000000#64 |

Isla does not apply Sail register initializers, and registers with no initializer are left as free symbols. The seeds therefore add Lean's initial values:
- `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, `__num_ctx_breakpoints` = -1 (their Sail initializers);
- `EventRegister` = 0b0 (Lean's oracle default; it has no initializer).

After seeding, a sweep of every Isla trace for registers read as unseeded `declare-const` symbols finds only genuine spec choices: the three exclusive-monitor splice choices and C27c `undefined : range(2, limit)`.

Memory uses the zero-memory profile: Isla runs with `--zero-memory`, and Lean back-fills each aligned 64-byte block with zeros on `OutOfMemoryRange` and re-runs the case.

## Cases (D461/D462)

No selected-771 generator survives. The cases are deterministic and committed:
- 771 forms from `instruction-inventory.json`.
- Word: `value | (sha256(root|cand:k) & ~mask)`. The candidate `k` for each form is the first of 8 for which Lean decodes to `ok` (`choice.json`, from a profile-A prepass over `cand.txt`), else 0.
- Oracles:
  - `zero`: GPRs 0, NZCV 0;
  - `ones`: GPRs 2^64−1, NZCV 0xF;
  - `one`: GPRs 1, NZCV 0;
  - `hash:k`: GPRs and NZCV from sha256.
- SP = 0x8000, PC = 0x4000.

The historical fixtures and counts are context only. They are **not replayable**: no generator survives, and the C47 IR does not reproduce (see Open items).

## Isla engine and IR (D455/D456/D459)

- Isla: upstream e9b5d945 plus `ir/patches/01..05`, from isla-arm 84d960b (snapshot isla-arm-c56-20261106T064952Z). The patched tree is byte-identical to the snapshot's patched source.
  - `ir/Cargo.lock` sha256 45ffde2e….
  - `isla-footprint` sha256 faaf8100….
- isla-sail plugin built against Sail 0.20.3 (SDK sail-3df5403-ocaml-5.4.1): sha256 d20dda06…, identical to the historical plugin.
- Evidence IR:
  - `ir/prep-overlay.sh` lays the model's committed Sail inputs over sail-arm 7d05816 `arm-v9.4-a/src`. The inputs are `model/sources/inputs` with `patches/series` applied; on main 692c0c97a0 that is byte-identical to the R3e inputs (`R3E-INPUTS.sha256`, checked). Lean-only inputs 07, 22 and 25 are not used; Isla uses its own `ir/splices/`.
  - Then `ir/gen-ir.sh` runs: cold run 9m47s, peak RSS 13.4 GB. Run it detached under the D436/D456 exemption (nice 19, MemoryMax slice).
  - Hashes are in `evidence/isla-tier2/RECEIPT.json`.
- `jib_ir.ml` warnings: Sail reports "44 warnings have been automatically suppressed" during IR generation. These are non-fatal, and IR generation completes (rc 0).
- Transport: a batched transport is part of the design (D459). One `isla-footprint` process runs per batch of 50 cases. Per case it writes a marker register, seeds registers in IR (the `-R` reset re-applies only non-case seeds), calls `sharedisa_control_step`, and stores the result bit.
  - A whole batch takes about 5 s, dominated by IR parsing.
  - Failing batches are bisected 50 → 10 → 1.
- `isla_trace.py` (historical) is not committed anywhere (G5) and is not used.

## Open items

- **439-byte C47 IR non-reproduction.** Rebuilding the C47 IR from the same inputs gives 177,187,355 bytes (sha 6af45722…), against 177,187,794 historically (640444ca…).
  - Ruled out: the plugin (identical sha) and the Isla sources (byte-identical).
  - Suspected: the libsail/sail binary or memo state.
  - This affects the historical evidence only. The evidence IR here is built fresh from committed sources.
- **Isla engine limit.** `04-int128-overflow-checked` refuses Sail integers beyond i128 rather than wrapping. MADD with all-ones operands, `(2^64−1)^2 + (2^64−1)`, exceeds i128::MAX, so `477.ones` is `partial:isla-failed`.
- **Coverage.** 201 of 771 forms agree only on exceptions under all 5 oracles at EL0 (profile A). For them, R3b checks the full exception state but says nothing about non-fault behaviour. Most are features the profile turns off (every FEAT outside the base set is off, so e.g. LSE atomics, FP16 SIMD, PAC, SHA512 decode as UNDEFINED); fewer are system/privileged forms. By group: A64-LDST-LSE-ATOMIC-MEMORY 30, A64-DPSFP-ADVANCED-SIMD-SCALAR-TWO-REG-MISC 24, A64-DPSFP-ADVANCED-SIMD-TWO-REG-MISC 11, A64-CONTROL-PAC-AUT-XPAC 10, A64-DPR-DATA-PROCESSING-TWO-SOURCE 8, A64-DPSFP-ADVANCED-SIMD-INDEXED-ELEMENT 8, A64-DPSFP-CRYPTO-SHA512-NEIGHBOURS 8, A64-BARRIER-CSDB 7, and 34 smaller groups.
  - EL1 runs for system forms are a natural follow-up.

## Running

```
export ISLA_TIER2_WORK=<dir with the Isla build>  ISLA_IR=<evidence a.ir>  ISLA_BIN=<isla-footprint>
export Z3_DIR=<z3 bin dir>  LEAN_MODEL_LIB=<model .lake/build/lib/lean>  LEAN_BIN=<lean v4.35.0>
export DEFS=<repo>/model/ArmFull/Defs.lean
tools/isla-tier2/run-evidence.sh OUTDIR      # ~15 min; writes OUTDIR/profileA, OUTDIR/profileB
```

`run-evidence.sh` generates the Lean runners (`RunnerA.lean`, `RunnerB.lean`), `InitDiff.lean` and the profile B config into OUTDIR. Their hashes are in `evidence/isla-tier2/RECEIPT.json`.

Reproduction check: run from the staged tree into a fresh directory, all 12 outputs (lean, isla, cmp, c29, c29mp and c29unk for each profile) are byte-identical to `evidence/isla-tier2/`.

IR: `ir/prep-overlay.sh <sail-arm> <repo>/model/sources WORK` (copies `inputs/`, applies `patches/series`, checks the result against `R3E-INPUTS.sha256`), then `SAIL_ACTIVATE=… ISLA_PLUGIN=… ir/gen-ir.sh WORK`, run detached.
