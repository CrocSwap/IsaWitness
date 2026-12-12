# Restored generator directories from old IsaWitness

Copied on 2026-12-12 from old IsaWitness (archive `~/fleet/repos/archive/IsaWitness-old-20261211`, commit
`1465a4a229c97bb829535c668f51b61b30a256fe`): `stdlib/tools/` (incl. `census/`), `stdlib/scripts/`, `chip/scripts/`
(incl. `cycle-audit/`, `probe-el0-mode.c`). File contents are unchanged; the 25 `.lean` files were renamed to
`.lean.txt` so they cannot be built. These are the generators, checkers and scripts of the old repository; they
assume its layout (`stdlib/` package root with `.model/`) and write to old module paths. See `../GENERATORS.tsv`.
