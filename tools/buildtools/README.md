# buildtools: shared generator build tooling for the rewrite

surge-stageb-1788, 2026-12-13. In service for phase B/C (D578): every generated module goes through pack.py
(<= 30 A725-s predicted) and place.py before its land. Calibration data (G-at-scale unit and batch TSVs, example plans)
stays outside the repo in GB10 ~/fleet/sprint/rewrite/buildtools/examples/; costmodel.json records each family's
source. Python standard library only, like `checks/rwcheck.py`. The tools themselves run no Lean
and no builds. Every number here is measured unless marked (estimate). Details are in `calibration.md`.

| file | what it does |
|---|---|
| `costmodel.py` | The per-module cost model: predicted Lake seconds from module text and import-closure size. Also holds the family registry and `calibrate-family`. |
| `pack.py` | The splitter/packer: generator units → modules, each ≤ 30 s (upper estimate). Small modules are merged only into closed merge sets that are off the critical path. |
| `place.py` | The placement check: predicts the cold build with pipeline's C5 simulator (`rwcheck.budget_checks`) before the output lands. |
| `calibrate.py` | Fits the global model and writes `calibration.md` (held-out error) and `costmodel.json`. |
| `graph.py` | Import graph and closure sizes for Lean source trees. |
| `selftest.py` | Checks the packer invariants on the synthetic examples (about 2 s). |
| `examples/` | `synth_g.py` (G-shaped plan), `synth_merge.py` (a chain plus side units), `repack_old.py` (re-pack existing modules, e.g. recipe G). |
| `solo-measurements.tsv` | The 31 prof-P* solo measurements, with their sources. |

## Core types and units (D574)

GB10 has two core types: cores 0–4 and 10–14 are Cortex-A725 (slow), and cores 5–9 and 15–19 are Cortex-X925
(about 2× faster solo).
- **Every cost in buildtools is in A725-seconds** (`costmodel.json` has `"unit": "A725-s"`).
- Every calibration input must carry its core:
  - `calibrate-units` needs a `core` column. Rows from X925 cores are dropped unless `--x925-factor` gives a
    factor measured for that workload.
  - `calibrate-family` needs `--core-type A725|X925|mixed`. A mixed (unpinned) build is refused without
    `--allow-mixed`.
- Measured on the solo set: R6/solo has median 0.92 on A725 cores (n = 15) and 1.76 on X925 cores (n = 16). So
  the same modules run about 1.9× faster on X925, consistent with D574.
- The global prior (R6, unpinned `-j12` on cores 0–11 = 7 A725 + 5 X925) is in mixed-core seconds. It is used only
  as a prior, never alone.
- G.ok: 128 of its 130 replay batches ran on A725 cores (0–4, 10–11). The 2 X925 batches (106 functions) are
  dropped. The 15 after-lemma tail times are not used yet, because their core is not recorded; the tail uses its
  pre-lemma (A725) times, which is pessimistic.

`place.py` loads the gate's own C5 from the rewrite branch (`git show refs/heads/rewrite:tools/checks/rwcheck.py`;
launch-1 owns it since D566). It falls back to the design-phase copy.

## Generator workflow

1. **Probe build, then calibrate the family.** Build at least 5 modules of the generator's real output, under the
   usual rules, and pass their Lake log to the tool:
   `costmodel.py calibrate-family G.ok --src-root <tree> --log build.log --prefix IsaWitness.ModelIface.G.Ok`
   Families are required: a generator with no family gets the cold-start bound (×6.8), which splits very finely.
   Recalibrate from each real build log; more data narrows the upper bound.
2. **Emit a manifest, not files.** The manifest lists units: a declaration group with its `text`, external
   `imports`, unit `deps`, and optional `group`, `extra` work features, or a measured `hint_s`. The format is in
   `pack.py --help`.
3. **Pack:** `pack.py manifest.json --plan plan.json --out-dir <tree> [--tree <roots> for closure sizes]`. The
   packer refuses any unit that alone is predicted over 30 s; the generator must split that unit itself.
4. **Place:** `place.py --tree <roots> --times <.lake/rw-times.tsv or lake logs> --plan plan.json
   [--replace-prefix <old generated prefix>] [--consumers c.json]`. The check runs C4/C5 with the plan at its
   median and at its upper estimates. It lists the plan modules on the predicted critical path and the plan's
   delta on all three C5 numbers. Exit 1 on a C4/C5 violation at median, or on any module whose upper estimate
   is over 60 s.
5. Land as usual. Then `rwcheck ingest` the real times and run `calibrate-family` on the same log.

## Measured accuracy (held out; R6 Lake times at 12 jobs on v10cold, 7,111 proof/library modules)

| setting | median factor off | within 2× | upper ≥ actual |
|---|---:|---:|---:|
| global model, random 20% held out (generators seen in training) | 1.52 | 65% | 91% |
| global model, **unseen generator** (leave one of 14 generator stems out) | **2.77** | 34% | 90% (q = 6.76) |
| **family calibrated on 5 modules** of the generator (the shipped procedure) | **1.43** | 74% | 92% |
| family calibrated on 10 modules | 1.47 | 71% | 94% |
| generated Sail model modules (never fitted) | 1.23 | 92% | 99.8% |
| prof-P* solo set (31 modules), global model | 3.82 | 32% | 74% |

- Module text alone does not predict an unseen generator. Per-theorem cost varies about 100× between
  generators, and the global model regresses to the mean: by time band it overpredicts modules under 2 s by
  1.2× and underpredicts modules over 60 s by 12×. With 5 shots the family's sum ratio is 0.82. Hence step 1.
- Errors also include contention noise. On the solo set, the R6/solo ratio alone spans 0.58–2.7×. The model
  predicts Lake wall seconds under load, which is the quantity C4/C5 record.
- The safety numbers for the 30 s split, 5-shot families: of 697 held-out modules really over 30 s, 656 have an
  upper estimate over 30 s. 10 modules over 60 s were missed (upper estimate ≤ 30 s). The cost of that safety:
  1,061 modules of ≤ 15 s get an upper estimate over 30 s and would be split needlessly, at about 0.6 s of fixed
  cost per extra module.

## Merging (packing)

- The cost of a merged module is `max(fixed(closure of the union) + Σ variable parts, 0.93 × Σ member estimates)`.
- **L4, re-measured** on modsys's 292 packs: the raw pack/member-sum ratio has median 0.68 and p90 0.98, and it
  is flat in pack size (2 members: 0.66; 8 or more: 0.64), which a fixed-cost saving cannot explain.
  - Control: 290 modules that are in both builds and in no pack ran 0.81× as long in the pack build.
  - Corrected for that, packing itself costs about **0.84×** the member sum (median), with **p90 1.20×**.
  - So 0.93 is a fair planning value, not a pessimistic one. A merge is worth at most 7% in planning.
- **Recipe G re-run through the packer** (`examples/repack_old.py`, family calibrated with those 10 modules
  held out): the 10 Exception.Internal modules (R6 sum 9.45 s) become one module, predicted 3.7 s median and
  12.5 s upper. Measured: 1.53 s solo, about 2.0 s at R6 load. The prediction is conservative.
- **Closed merge sets:** no member reaches another member by any path (tracked with ancestor/descendant
  bitsets), so no cycle can form and no member's olean is needed. A merge is accepted only if the plan's
  critical path (including the ready times of external imports) does not grow. Modules on the critical path are
  never merged.
- **Split:** units are packed level by level of the unit DAG. On a narrow level, a unit on the critical path gets
  a module of its own. A wide level is spread over up to 20 modules (target = level work / 20, at least 10 s).
  On the synthetic 2,000-function G plan, the spreading cut the plan's critical path from 92 to 52 s (upper).

## The placement check on today's tree

`place.py` reproduces baseline.md for v10cold with the R6 times: 70,797 core-s, critical path 1,986 s, simulated
3,875 s. In the synthetic G plan, wiring the plan's root in front of `ArmFull.Defs` makes three plan modules
critical, at +6.5 s (median) or +22.2 s (upper). Wiring it in front of `SummaryAuto.S01C1P1`, which starts later,
leaves the plan off the critical path (delta 0).

## Limits

- The model is fitted on old-tree code. New generator styles are covered only through family calibration.
- Closure sizes for planned modules are approximate: external closure from `--tree`, plus the count of internal
  dependencies.
- The packer's critical path is local to the plan (plus `ready` times). The global effect is what `place.py`
  checks.
- No chain-merging of consecutive tiny critical units (estimate: small).
- Times come from contended builds. A module timed on an overloaded machine reads high, which errs toward
  splitting.

## Family G.ok (refit 02:45Z, A725-seconds only, D574)

- Source: `~/fleet/sprint/rewrite/g-scale/res/all.tsv`, replay timings of 8,784 assume-guarantee ok.f functions.
  - Cores come from `res/*.driver.log`; 128 of the 130 replay batches ran on A725 cores. The 106 functions timed on
    X925 cores are dropped.
  - The 15 reset-tail functions use their after-lemma times (`res/reglem15.tsv`, core 1 = A725).
  - Writes come from `writes-8784.tsv`.
  - `examples/gscale_units.py ... --override res/reglem15.tsv --override-core 1` builds the unit and batch TSVs.
- Model: seconds = 1.66 per module + sum over units of (0.0080 + 0.00077 x steps + 0.00035 x steps^2/1000
  + 0.00042 x writes). The generator knows steps and writes exactly before the build.
- Held out:
  - per unit: **1.17x median off, 89% within 2x**;
  - per real batch (117 A725 batches): actual/predicted median 1.01, max 2.08; 91% of batches are at or below the
    upper estimate (**q_upper 1.25**).
- Packed: 8,784 units -> 58 modules, each <= 30 A725-s upper.
  - **1,354 core-s median, 1,689 upper**.
  - Plan critical path 60 s upper, with F ready at 15 s and G-data at 30 s.
- surge-program-a has queued an A725-only rerun of all 8,784 functions with per-register lemmas and LeB
  (`res/leb.tsv`, with a core column). Refit G.ok from it when it is done.
