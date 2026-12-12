# Restored historical statement texts (not built)

Every file in this directory except this README was copied on 2026-12-12 from the old IsaWitness repository
(archive `~/fleet/repos/archive/IsaWitness-old-20261211`, commit `1465a4a229c97bb829535c668f51b61b30a256fe`,
path `docs/armcert/`), unchanged and byte-identical (13/13 files checked against the git blobs). Restored under boss
decision 446 (Doug, 2026-12-12).

What they are: the Phase-0 statement texts for L1/L2 and their freeze hashes, including the amendment history recorded
in the `.sha256` comment lines:
- `l1-summary-phase0-statements.signed.lean.txt`: the S1/S2 text Doug signed on 2026-12-09; `.lean.txt` is the
  amended version (S1.3).
- `cycle-phase0-statements.lean.txt` (S3-S7), `l1-archfacts-statements.lean.txt` (C1-C3),
  `l2-gb10-cycle-statements.lean.txt` (GB10 cycle).
- `summaryauto-manifest.tsv`: module/sha256 manifest of the generated SummaryAuto modules in the old repository.
- `drafts/`: unsigned drafts (S3 combined amendment, S7c scope, S3 open obligations).

They are `.lean.txt` / `.md` / `.tsv` files and are in no Lake target. The current statements live in the
repository's Lean sources; these texts are a record, not the current statements.

## Check done on restore (2026-12-12)
The `.sha256` files carry comments and trailing annotations, so `sha256sum -c` cannot read them directly. Each hash
line was checked separately: 5/5 entries match (`cycle-phase0`, `l1-archfacts`, `l1-summary-phase0` signed and
amended, `l2-gb10-cycle`).
