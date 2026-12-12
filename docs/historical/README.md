# Restored historical trust documents (old IsaWitness v9 public release)

Every file in this directory and its `model/` and `observers/` subdirectories, except this README, was copied on
2026-12-12 from the old IsaWitness repository (archive `~/fleet/repos/archive/IsaWitness-old-20261211`, commit
`1465a4a229c97bb829535c668f51b61b30a256fe`), unchanged and byte-identical (13/13 files checked against the git
blobs). Restored under boss decision 446 (Doug, 2026-12-12).

| file here | old path |
|---|---|
| `BUILD.md`, `CI-AND-CACHE.md`, `CLAIMS.md`, `LIMITATIONS.md`, `PROVIDER-STATUS.md`, `REPRODUCIBILITY.md`, `RUNTIME-REPRODUCTION.md`, `TRUST-BASE.md`, `SHA256SUMS`, `DOC-MANIFEST.json` | `docs/` |
| `AXIOMS.md` | `AXIOMS.md` (repo root) |
| `model/AXIOMS.md` | `model/AXIOMS.md` |
| `observers/AXIOMS.md` | `observers/AXIOMS.md` |

They describe the old repository's v9 public release (its claims, trust base, limitations, build and reproduction
recipe, axiom policy, CI and cache). They are a historical record and say nothing about the current repository; its
current trust base is the draft in [`../TRUST-BASE.md`](../TRUST-BASE.md). Their relative links point at the old
layout and were not edited; the old `evidence/` tree is now at `../../evidence/historical/`.

## `SHA256SUMS` check (2026-12-12)
With the `../evidence/` prefix mapped to `../../evidence/historical/`, 16 of 17 entries match. `LIMITATIONS.md`
does not: the old repository edited it at `115f0953` (2026-12-10, FSQRT inventory exclusion) after `SHA256SUMS` was
last written (`f7dc1b00`, 2026-11-20); the listed hash `bfd4fab3...` is the `f7dc1b00` version. The mismatch already
existed at the old commit; the copy here is byte-identical to it.
