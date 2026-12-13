# SatValid re-sign package (D618): DRAFT for Doug (prepared by l4-fidelity; statements by cycle-design)

Why: finding D616. As signed under D613, `cycle_satisfiable_stmt`, `cycle_satisfiable_mapped_stmt` and
`negativeControl_stmt` are false. `SatValid` did not tie the witness PE's features and census to what the S3
premises force; for example, `gb10` with `FEAT_LSE2 := some false` still satisfies it, but no state meets
`S3RunHypsV2.memCfg`. A list of "forced features" can't be shown complete: through the model, the premises reach
17k definitions and 219 features. So, per D618 (Doug's choice A), `SatValid` now pins the witness PE to a NAMED
reference configuration, R1.

What Doug signs: only `SatValid` (in `D601-L2Sat-generic-amend.lean`) and the reference data
`D601-RefConfigR1.lean`. Every other item of the D613 set is unchanged: `cycle_stmt`, `chipPart*`, `cfg`,
`userReadyCycle`, `KeptCondition*`, `CycleChipValid(Full)`, `SatChoices`, and the texts of the three sat/negctl
statements.

## Changes against the signed D613 `D601-L2Sat-generic.lean` (full textual diff: `DIFF.txt`)
1. New field `refR1 : ∀ h : ch.witnessPe < chip.peCount, RefConfig.R1.Matches (chip.core ⟨ch.witnessPe, h⟩)
   ch.unmeasuredFeature ∧ chip.firmware.scrEl3 = RefConfig.R1.scrEl3`.
2. Field `pmu`: `.map (ch.pmuCounterCount ∈ ·) = some true` becomes `.map (fun cs => decide (ch.pmuCounterCount
   ∈ cs)) = some true`. The meaning is the same. As signed it compared an `Option Prop`, which is not decidable,
   so the instance could not close it by `decide` (C12).
3. The `SatValid` docstring: NEW → CHANGED (D618), with the flag below.
4. One import: `CycleDraft.RefConfigR1`.

## NEW: `D601-RefConfigR1.lean` (generated; no chip name)
- `structure RefConfig`: features, ID rows, PA bits, max SVE/SME vector bits, debug resources, PMU counter counts,
  DCZID block size, SCR_EL3.
- `RefConfig.R1` ("Armv9.2 reference configuration R1"):
  - all **258** features, each exactly once in index order. D618's text says 259, but `Feature` has 258
    constructors; v10's `Vector Bool 259` has a spurious last index.
  - 23 ID rows: every ID register except MIDR/REVIDR.
  - PA 40, SVE 128, SME none, debug (6, 4, 2), PMU [6, 20], DCZID BS 4, and the SCR_EL3 bits.
- `RefConfig.Matches` and its `Decidable` instance.
- Generator: `D618-gen/`. `RefGen.lean` reads the values out of v10's witness core; `mkRef.py` writes the file and
  asserts 258 distinct features; `mkAmend.py` splices `SatValid`.

## Flags for Doug
1. **Generality** (the point of D618): the generic sat/negctl theorems hold for any profile whose witness PE
   matches R1. Their generality covers ID values (MIDR/REVIDR), caches, the memory map and the other PEs. A chip
   that doesn't match R1 needs a new reference configuration (data plus re-sign).
2. **Beyond boss's field list**: R1 also pins the ID rows other than MIDR/REVIDR, because the model reads
   ID_AA64PFR0, MMFR0-2, ISAR* and others while building the witness.
3. **258, not 259**, as above. The probe proves `R1.features.map (num_of_Feature ·.1) = (List.range 258).map
   Int.ofNat` by `decide`, so no feature is missing or duplicated. A missing feature is exactly the D616 failure.
4. **Decidability**: `refR1` is decided with core's `forall_prop_decidable`; no new instance.

## Evidence
- `D601-satvalid-gb10-probe.lean`: `SatValid gb10 gb10Choices` by `decide` (all fields, including `refR1`), plus
  the 258-feature check. 1.73 s in total on A725 core 2. It needs `set_option maxRecDepth 8000`.
- The amendment and RefConfigR1 compile against v10cold (A725 core 2: 1.1 s and 1.0 s). No sorry, native_decide,
  bv_decide or ofReduceBool. No line is over 100 columns.
- The sat/negctl proofs are v10's GB10 proofs, transported to R1. That work is cycle-design's and has not been done
  yet; this package changes statements only.
