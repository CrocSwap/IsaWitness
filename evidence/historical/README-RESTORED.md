# Restored historical evidence (not current evidence)

Everything in this directory except this file was copied on 2026-12-12 from the old IsaWitness repository
(archive `~/fleet/repos/archive/IsaWitness-old-20261211`, commit `1465a4a229c97bb829535c668f51b61b30a256fe`,
path `evidence/`), unchanged and byte-identical (all 1,548 files checked against the git blobs). Restored under boss
decision 446 (Doug, 2026-12-12) because the new IsaWitness (rooted 2026-12-11) carried none of it over.

What it describes:
- `selected771-batches/`, `selected-cases.json`, `selected-cases-manifest.json`, `cross-validation-summary.json`,
  `instruction-inventory.json`: Isla tier-2 / selected-case comparison receipts for 771 instruction forms. **These
  were produced on pre-v9 model inputs (an earlier 1,481-module model context) and were never bound to model v9.**
  A re-run on the reconstructed Sail sources is planned under D-MODEL-PROVENANCE (boss decision 444).
- `model-equivalence/`: the v9 legacy-header to public-header equivalence report and residual certification, with the
  two v9 post-pass programs (`packed_module_postpass.py`, `expose_syntax_postpass.py`).
- `*cold-build*.json`, `cache-roundtrip.json`, `source-fetch-cold.json`, `provider-precommit.json`,
  `runtime-*.json`, `v1-frozen-model-sources.json`: cold-build, cache, runtime and frozen-model source receipts from
  the old repository.

Nothing here is a claim about the current repository; it is a historical record.

## Checks done on restore (2026-12-12)
- Byte identity: 1,548/1,548 files match the old commit's blobs.
- `selected-cases-manifest.json`: 1,525/1,525 `public_sha256` entries match the restored files; all 1,525
  report links in `selected-cases.json` resolve.
- Relative links in the copied READMEs (left unedited) that no longer resolve from this location:
  - `README.md` -> `../docs/RUNTIME-REPRODUCTION.md`: restored separately to `docs/historical/RUNTIME-REPRODUCTION.md`
    (task 2 of D446).
  - `model-equivalence/README.md` -> `../../model/CANONICAL-SOURCES.sha256`: meant the repo-root `model/` file; the
    current `model/CANONICAL-SOURCES.sha256` is byte-identical to the old one (sha256 `c61f8e71...b7a8`).
  - `model-equivalence/README.md` -> `../../docs/SHA256SUMS`: restored separately to `docs/historical/SHA256SUMS`
    (task 2 of D446).
