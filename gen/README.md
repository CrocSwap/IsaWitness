# Generators of committed generated files (restored, not built)

Restored 2026-12-12 under boss decision 446 (Doug). Nothing under `gen/` is in any Lake target (the root
`lakefile.toml` declares no library; package libraries live under `packages/`). Restored Lean files are renamed
`*.lean.txt` so no tool treats them as sources.

[`GENERATORS.tsv`](GENERATORS.tsv) maps every committed file whose header says it was generated to the program that
generated it: `generated_path`, `generator_path` (where the generator now lives in this repository, or its name if
missing), `source_of_generator` (repo@sha:path, or the scratch path it was copied from), `regeneration_command`
(only when the generator records a usage line), `status` (found / missing), and `sample_regen_2026-12-12`.
A file citing two generators (for example a `formsplit.py` shard of `genfp2.py` output) has one row per generator.

| directory | contents | source |
|---|---|---|
| `old-isawitness/` | old `stdlib/tools/`, `stdlib/scripts/`, `chip/scripts/` (incl. `cycle-audit/`, `probe-el0-mode.c`), whole directories | old IsaWitness `1465a4a229c97bb829535c668f51b61b30a256fe`, unchanged except `.lean` -> `.lean.txt` |
| `isawitness-branches/` | `gen/*.py` generators that were committed only on IsaWitness side branches | the IsaWitness commit named per file in GENERATORS.tsv |
| `scratch/` | generators that were never in git, copied from agent scratch | GB10 `~/fleet/sprint/...` (path mirrored under `scratch/gb10-sprint/`) and one Mac sprint file (`scratch/mac/`) |

## Counts (2026-12-12)
- 2,645 generated files in main (excluding `evidence/historical/` and `docs/`), 2,647 rows.
- Generators: 289 found, 5 missing (the SummaryAuto planner, 246 files; burn-1 `gen_hint.py`, 10 files;
  burn-1 `us/gen.py`, 1; `mkmz.py`, 1; `geninv_esb.py`, 1).
- The Arm model (`model/ArmFull/**`) is one row: its generator and Sail inputs are the subject of the
  D-MODEL-PROVENANCE reconstruction and are not copied here.
- Not listed: files whose "generated" wording refers to in-build Lean commands (`drive_interface`, `source_no_user`,
  `source_no_return`, `#prop_gen`); those proofs are produced and kernel-checked during the build.

## Sample regeneration (2026-12-12)
Five cheap generators were run (each under 1 s, no Lean build) in a scratch extract of the old `stdlib/` with the
current `model/` as `.model`: `gen_ldst_atomic128.py` (3 files), `gen_addsub_imm.py` (12), `gen_addsub_shift.py` (12),
`gen_ldst_atomic.py` (30), `gen_integer_pac.py` (8). All 65 outputs are byte-identical to the old repository's
committed files. None is byte-identical to the current main file: the port to this repository remapped imports,
split definitions into `.Defs` siblings and dropped `#print axioms` lines, so current files are generator output plus
that port transformation (`PORT.py`).

## Limits
- Scratch generators are copied without their input files (for example `inv-wit.txt`); several need those inputs or
  a compiled package to run. Where two scratch copies differed, the one matching the generated header was taken
  (`geninv.py`: `ct-1-scratch/l1c-arch-20261209`, not `ct-1-scratch/geninv.py`).
- The scratch search covered GB10 `~/fleet/sprint`, `~/fleet/tools`, `~/fleet/repos` (not the archive),
  `~/fleet/backups/seeds-20261212`, `~/git`, and Mac `~/sith/toys/formalVerif` and `~/backups/seeds-20261212`, by
  file name to depth 9; the GB10 name search stopped at its 9-minute cap, so a missing generator could still exist
  in an unsearched part of `~/fleet/sprint`. A content search for the SummaryAuto planner over all sprint `*.py`
  found nothing.
- Chip-fact inputs under `packages/Chip/gen/gb10/inputs/` cite `generate-static-inputs.py` and
  `gb10-profile/generate.py`; both were found (paths in GENERATORS.tsv) and left to the chip-fact restore.
