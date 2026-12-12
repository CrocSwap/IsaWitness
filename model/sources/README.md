# Model sources

This directory holds everything needed to regenerate the Sail Arm model in `model/ArmFull` from
public upstream sources and our own patch files.

| Part | Where | Pinned in |
| --- | --- | --- |
| Arm model, Sail | `inputs/sail-inputs/`: 22 files verbatim from rems-project/sail-arm `7d058164` (`arm-v9.4-a/src/`), plus 10 ArmCert files (07, 23-31) | `UPSTREAM.json` `sail_arm` |
| Model changes since the frozen C47 inputs | `patches/`, applied in `patches/series` order, one file per change | each patch's header |
| Generator | rems-project/sail `3df54034` + `generator/0001-armcert-lean-backend.patch` | `UPSTREAM.json` `sail` |
| Generator command and parameters | `regen.sh` step 3 | `UPSTREAM.json` `generator_command` |
| Lean import file | `import/ArmExtrasFork.lean` | manifest |
| Raw lean-sail runtime | `runtime-raw/` | `UPSTREAM.json` `lean_sail_runtime` |
| Post-passes and their order | `postpass/`, `regen.sh` step 4 | `UPSTREAM.json` `post_passes` |
| Acceptance result | `ACCEPTANCE.json` | |

`SOURCE-MANIFEST.sha256` lists every file here except itself and `ACCEPTANCE.json`. Its SHA-256 is
recorded in `model/REVISION.json` as `sources.source_manifest_sha256`.

## Regenerating

```sh
# once: build the generator
git clone https://github.com/rems-project/sail && cd sail && git checkout 3df54034910b31a1e00d948ee965b2e9603d68e0
git apply <repo>/model/sources/generator/0001-armcert-lean-backend.patch
dune build --release -j 4 src/bin/sail.exe src/sail_lean_backend/sail_plugin_lean.cmxs
# each run
SAIL_SRC=$PWD model/sources/regen.sh /path/to/out
```

The generator is single-threaded. It needs about 20 GB of RAM, and a run takes about 37 minutes
from cold, or about 11-13 minutes with `Z3_CACHE` set to a warm memo file and
`OCAMLRUNPARAM=s=8M,o=200`. Neither setting changes the output. `regen.sh` checks the manifest,
applies the patches, generates, runs both post-passes and then `check.py`. `check.py` compares
the result with `model/CANONICAL-SOURCES.sha256` and writes `OUT/check.json`.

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

`check.py` accepts exactly those lines and nothing else.

## Patches

| # | File | Area | Author |
| --- | --- | --- | --- |
| 001 | `001-vl-armcert-require-vector-length.patch` | SVE/SME vector length invariant | modsys |
| 002 | `002-vl-maybezerosveuppers-lazy.patch` | lazy VL read | modsys |
| 003 | `003-impdefs-profile-stubs.patch` | features and EL from the chip profile | modsys |
| 004-011 | `004-bti-*` ... `011-bti-*` | BTI: BranchTargetCheck, BTypeNext, EndOfDecode | runtime-arch |
