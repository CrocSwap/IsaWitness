# IsaWitness trust base (current repository)

**DRAFT for Doug's review (boss, 2026-12-12, decision 446). Not a release document. Every statement below was checked
against the repository or the fleet machines on 2026-12-12; where provenance is incomplete, this says so.**

A result proved in IsaWitness depends on the components below. The historical v9 release documents (claims,
limitations, build recipe, axiom policy) are kept unchanged in [`historical/`](historical/README.md).

## Trusted components

| component | pin in this repository | provenance status (2026-12-12) |
|---|---|---|
| Lean 4 toolchain (kernel) | `lean-toolchain`: `leanprover/lean4:v4.35.0` (same pin in `model/` and every `packages/*/`) | Official upstream release. |
| `lean-sail` runtime | `vendor/lean-sail/`: upstream rems-project/lean-sail commit `c816ea7a`, local edits in `edits.json`, per-file hashes in `UPSTREAM.json` and `RUNTIME-SOURCES.sha256` | All 11 runtime sources are committed and match `RUNTIME-SOURCES.sha256` (checked 2026-12-12). The upstream commit itself is in no local repository. |
| Sail-derived Arm model, revision v9 | `model/` (`ArmFull`: 1,560 generated modules; `REVISION.json`; `CANONICAL-SOURCES.sha256`, sha256 `c61f8e71...`) | **Provenance incomplete.** The generated Lean is committed, but the Sail inputs and the exact generation command for v9 are not in any repository, and `REVISION.json`'s `proof_commit` `83c8f981` exists in no repository found. `CANONICAL-SOURCES.sha256` hashes only the generated Lean output, not Sail inputs, generator or flags. The Sail sources are being reconstructed under disposition D-MODEL-PROVENANCE; see `model/sources` once that lands (not present yet). |
| Arm architecture specification (via sail-arm) | none recorded | The upstream sail-arm revision is not pinned by id anywhere audited; it exists only as content inside the generator fork's tree. |
| Generator: Sail with the Lean backend (sail-lean-backend fork) | none in this repository | Fork source in sail-lean-backend (generation commit `da4d2b67` per its ARMCERT-SOURCE-CUT.json, on the Mac and GB10 mirrors); pristine Sail `3df5403` SDK seeds on its branch `vendor/sail-sdk-3df5403`. The binary build command is not recorded in git. |
| Model post-pass programs | none in this repository | `module_postpass.py`, `expose_repr_postpass.py`, `expose_syntax_postpass.py`, `packed_module_postpass.py` are tracked in the GB10 fleet-tools repository (`signed-cone-gate/tools/`, commit `9d58691`). Byte-identical copies of the last two are in `evidence/historical/model-equivalence/`. The command line used for v9 is not recorded. |

## Evidence status

- **Isla tier-2 comparison (Sail-to-Lean translation check):** the receipts in `evidence/historical/` (771 selected
  forms) were produced on pre-v9 model inputs and were never bound to v9. A re-run on the reconstructed v9 Sail
  sources (and then v10) is planned under D-MODEL-PROVENANCE. These checks test the Sail-to-Lean translation, not
  Sail against the Arm specification.
- **v9 header equivalence:** `evidence/historical/model-equivalence/` records the old repository's legacy-header to
  public-header comparison for v9. It covers that header transition only.
- **No current evidence** yet binds the committed v9 model to committed Sail sources.

## Not covered here

Axiom policy, per-chip premises (GB10) and operating-system premises are stated in the Lean sources and release card;
this draft does not restate or audit them.
