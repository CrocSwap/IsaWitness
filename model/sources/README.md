# Model sources

This directory holds everything needed to regenerate the Sail Arm model in `model/ArmFull` from
public upstream sources and our own patch files.

| Part | Where | Pinned in |
| --- | --- | --- |
| Arm model, Sail | `inputs/sail-inputs/`: 22 files verbatim from rems-project/sail-arm `7d058164` (`arm-v9.4-a/src/`), plus 10 ArmCert files (07, 23-31) | `UPSTREAM.json` `sail_arm` |
| Model changes since the frozen C47 inputs | `patches/`, applied in `patches/series` order, one file per change | each patch's header |
| Generator | rems-project/sail `3df54034` + `generator/0001-armcert-lean-backend.patch`, then `generator/0002-fixed-choice-sites.patch` and `generator/0003-atomic-variety-without-result.patch` | `UPSTREAM.json` `sail` |
| Generator command and parameters | `regen.sh` step 3 | `UPSTREAM.json` `generator_command` |
| Lean import file | `import/ArmExtrasFork.lean` | manifest |
| Sail runtime, not generated | `vendor/sail-runtime/` | `UPSTREAM.json` `sail_runtime` |
| Post-passes and their order | `postpass/`, `regen.sh` step 4 | `UPSTREAM.json` `post_passes` |
| Acceptance result | `ACCEPTANCE.json` | |

`SOURCE-MANIFEST.sha256` lists every file here except itself and `ACCEPTANCE.json`. Its SHA-256 is
recorded in `model/REVISION.json` as `sources.source_manifest_sha256`.

The Sail runtime that the model imports is not generated. It is in [`vendor/sail-runtime`](../../vendor/sail-runtime/README.md).

## Regenerating

The generator needs OCaml 5.4.1 with the packages in `generator/sail-toolchain.export`, and Z3 5.1.0 on `PATH`.

```sh
# once: build the generator
git clone https://github.com/rems-project/sail && cd sail && git checkout 3df54034910b31a1e00d948ee965b2e9603d68e0
git apply <repo>/model/sources/generator/0001-armcert-lean-backend.patch
git apply <repo>/model/sources/generator/0002-fixed-choice-sites.patch
git apply <repo>/model/sources/generator/0003-atomic-variety-without-result.patch
dune build --release -j 4 src/bin/sail.exe src/sail_lean_backend/sail_plugin_lean.cmxs
# each run, from the root of this repository
SAIL_SRC=/path/to/sail model/sources/regen.sh /path/to/out
```

The generator is single-threaded. It needs about 20 GB of RAM, and a run takes about 37 minutes
from cold, or about 11-13 minutes with `Z3_CACHE` set to a warm memo file and
`OCAMLRUNPARAM=s=8M,o=200`. Neither setting changes the output. `regen.sh` checks the manifest,
applies the patches, generates, runs all four post-passes and then `check.py`. `check.py` compares
the result with `model/CANONICAL-SOURCES.sha256` and writes `OUT/check.json`.

To check the files in this repository against the same list, run
`sha256sum --quiet -c model/CANONICAL-SOURCES.sha256` from its root. It prints nothing if all are the same.

## Status of v9

Model v9 was generated on 2026-11-16 from Sail sources that were never committed. Those sources
were reconstructed on 2026-12-12 (D434). The reconstruction worked from three things: native-1's
raw generator output (commit `c0615b9e`), the frozen C47 inputs, and the decision records for
the v3-v9 model patches. Doug accepted the result (D464):

* 1,551 of the 1,560 generated ArmFull files are byte-identical to native-1's raw v9 output.
  After the post-passes, they and the 11 runtime files match `CANONICAL-SOURCES.sha256` exactly.
* The other 9 files differ only in the `Type quantifiers` doc comment of 13 declarations. That
  comment names Sail's fresh existential variables (`k_ex<N>_`), and N is off by 130 or 131.
  The patches reproduce v9's semantics, but at some point their text opens a different number
  of existentials in the type checker than native-1's did. Details are in `ACCEPTANCE.json`.

The v9 record documents those differences. For v10, v11, v12 and v13, `check.py` requires exact matches.

## Patches

| # | File | Area | Author |
| --- | --- | --- | --- |
| 001 | `001-vl-armcert-require-vector-length.patch` | SVE/SME vector length invariant | modsys |
| 002 | `002-vl-maybezerosveuppers-lazy.patch` | lazy VL read | modsys |
| 003 | `003-impdefs-profile-stubs.patch` | features and EL from the chip profile | modsys |
| 004-011 | `004-bti-*` ... `011-bti-*` | BTI: BranchTargetCheck, BTypeNext, EndOfDecode | runtime-arch |
| 012 | `012-msr-xt-restore.patch` | MSR leaves `X[t]` unchanged when the instruction raises an exception | |
| 013 | `013-gb10-cache-and-fp-trap-answers.patch` | IC IVAU and floating-point traps as on GB10 | |
| 014 | `014-gb10-dc-cvau-answer.patch` | DC CVAU as on GB10 | |
| 015 | `015-gb10-fpcr-len-stride.patch` | either result for LEN and STRIDE at each read of FPCR | |
| 016 | `016-atomic-acquire-release-apart.patch` | atomics: the read carries only acquire, the write only release | |
| 017 | `017-cas-zero-register-no-acquire.patch` | single compare-and-swap has no acquire if Rs is 31 | |
| 018 | `018-ldiapp-acquire-pc.patch` | LDIAPP is a Load-AcquirePC | |
| 019 | `019-atomic-result-thrown-away.patch` | the interface says which atomic reads throw their result away | |
| 020 | `020-nontemporal-read.patch` | reads with a non-temporal hint get access kinds of their own | |

## Patches 001-003 (VL/SVL + feature profile)

Owner: modsys-44b2 (R2-b). All three apply with `patch -p0` from the directory that contains `sail-inputs/`, in order, before 004-011.

- **001 `vl-armcert-require-vector-length`** (03-v8_base). Adds the armcert helper `__ArmCertRequireVectorLength`, which asserts VL in {128..2048, powers of two} and returns it. CurrentNSVL_read and CurrentSVL_read return through it. CurrentVL_read evaluates only the selected branch, as ASL does. The 7 inserted lines produce v9's +7 location shift.
- **002 `vl-maybezerosveuppers-lazy`** (03-v8_base). MaybeZeroSVEUppers reads VL and SVL where they are used, not at entry, matching ASL (-2 lines).
- **003 `impdefs-profile-stubs`** (09-impdefs). HaveEL, HaveAArch32, HaveAArch32EL, HasArchVersion, HaveFP16Ext and MaxImplementedVL are derived from the feature profile instead of constant stubs (+42 lines). As a result, HaveEL/HighestEL/IsHighestEL become effectful. That accounts for about 2170 call-shape diffs, including the 82 AMU handlers, which keep their EL check (D449).

Evidence: every v9 assert location in 03/09 is exact (loccheck 0 bad). In R3e, all defs from these files are byte-identical to native-1's raw v9.
Deviations from Arm: none in behaviour. 001's helper is an armcert addition that makes the `vector_length` type invariant explicit.
Known residual (D464, accepted): the source layout of 003 is inferred from line counts. Sail's existential counter (k_ex in doc comments) differs from v9 by +130/+131 in 13 defs; the Lean bodies are identical.
Records: D434, D449, D464; l4-fidelity R2 conventions (20261212T174624); defdiffs r1a/r3e-vs-v9legacy.tsv.

## Patches 004-011: R2-a (runtime-arch-790c): BTI / fetch / EndOfDecode

Eight patches reconstruct the v9 Sail edits for Branch Target Identification on top of the C47 frozen sail-inputs and
modsys's R2-b 001-003. Apply in order 001-008 (R4 numbers 004-011) with `patch -p0` from the run directory.
- 001-004 change the BTI machinery: BranchTargetCheck no longer clears BTypeNext, the new helper __ArmCertEndOfDecode
  runs the check once per instruction, CheckSystemAccess no longer calls it, exception entry clears BTypeNext, and the
  fetch epilogue clears BTypeNext after committing PSTATE.BTYPE.
- 005-008 place __ArmCertEndOfDecode() at every A64 end-of-decode point: 14,226 decode sites, 6 SME vector-length reads,
  10 top-level fallbacks, and 4 PAC-hint overrides in 26-armcert_c27.sail.
- Basis: the Arm A64 ASL 2025-12 EndOfDecode / BranchTargetCheck / BTypeNext; site placement read off the compiled v9.
- Result: R3e-t reproduces every BTI and EndOfDecode definition of v9 byte-identically (0 residual from these patches).
- Cross-check: in all 2,812 A64 decodes, every UNDEF / NOP / execute outcome is preceded by the BTI check (0 gaps).
- Deviations from Arm: MD-BTI-B5 (003: extra BTypeNext clear on exception entry) and MD-BTI-EOD-IMPLICIT (005/008:
  implicit Decode_OK written as an explicit call). Open: BTI vs UNDEFINED priority for unallocated encodings (007),
  unverified against DDI 0487.
- Generators: derive.py, series.py, p006.py, p007.py, p008.py in ~/fleet/sprint/runtime-arch-r2a (GB10).
