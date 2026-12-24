# Extended Differential Validation & Per-Candidate Verdict Check (Reviewer-2 Item 4)

Addresses Reviewer-2 Cat port MED-1 (subsystem coverage), MED-2 (EL0 DC/IC scope), and LOW-4
(per-candidate verdict comparison).

**What these tests do not cover.** They take the events of each program from `herd7`. They do not test how our model turns
an instruction into events. That step has a [known defect](../TRUST-BASE.md#known-defect-ordering-of-some-atomic-instructions)
for some atomic instructions.

## 1. Per-Candidate Verdict Comparison (`tools/memmodel/validate_herd.py`)

`validate_herd.py` now compares **both** allowed final-state sets **and** exact per-candidate
consistency verdicts against `herd7 7.59` (`6a13e0317d`):
- `herd7 -through all -show all` enumerates all candidate executions (`all_cands`);
- `herd7 -show all` enumerates `herd7`'s exact accepted candidates (`ok_cands`);
- each candidate is canonicalized by `(sorted(events), sorted(rf), sorted(co), state)` and checked
  1-to-1 against `IsaWitness.Std.MemModel.Check.checkConsistent` (`lean_ok == herd_ok` and
  `lean_sigs == herd_sigs`).

## 2. Validation Results (117/117 PASS, 0 Mismatches, 0 Skipped)

| Suite | Mode | Tests | State Match | Per-Candidate Match | Wall Time |
|---|---|---:|---:|---:|---:|
| `catalogue/aarch64` (slice 0..43) | EL0 standard | 43 | **43/43** | **43/43** | 133.2 s |
| `catalogue/aarch64` (slice 43..86) | EL0 standard | 43 | **43/43** | **43/43** | 176.7 s |
| `catalogue/aarch64-mixed` | `--mixed` | 20 | **20/20** | **20/20** | 151.9 s |
| `tools/memmodel/tests-ext` | EL0 extended | 11 | **11/11** | **11/11** | 8.1 s |
| **Total** | | **117** | **117/117** | **117/117** | |

## 3. Extended Subsystem Corpus (`tools/memmodel/tests-ext/`, 11/11 PASS)

- **ISB (`IFB-ob`)**: `MP+dmb.sy+ctrlisb` (3/4 allowed), `LB+ctrlisb+dmb.sy` (3/4 allowed),
  `MP+dmb.sy+isb` (4/4 allowed — bare `ISB` without control dependency does not order loads).
- **DSB (`DSB-ob`)**: `MP+dsb.sys` (3/4), `MP+dsb.st+dsb.ld` (3/4), `SB+dsb.sys` (3/4),
  `SB+dsb.st+dsb.sy` (3/4).
- **LDP/STP pair (`sm` / `sca-class`)**: `MP+dmb.sy+ldp` (4/4), `MP+stp+dmb.ld` (4/4),
  `CoRR+ldp` (4/4).
- **DC.CVAU smoke (`po-scl-ob`)**: `MP+dc.cvau+dmb.sy` (3/4).

## 4. EL0 Scope Clarification (Cat MED-2 & LOW-1/2)

The validated EL0 core scope of `IsaWitness.Std.MemModel.Cat.Consistent` covers **explicit
data memory accesses, barriers (`DMB`/`DSB`/`ISB`), dependencies, and atomics/exclusives**
(`vmsa = false`, `ifetch = false`, `memtag = false`). Specifically:
- `DC.CVAU` and `IC` cache-maintenance events are **dropped from the EL0 data-only soundness claim**
  until `ifetch` (`Instr-obs`, `DC-after` enumeration, and `IC.IVAU` vs `IC.IALLU*` split) is
  ported.
- `TagCheck & FAULT` in `tc-before`, `ets-ob`, and `TLBI` in `DSB-ob` are omitted (outside EL0
  non-MTE / non-VMSA scope).
