# RESOLVED (Doug D651, 2026-12-13 08:12Z: SatValid re-sign D618, docs/statements/l2-D618/)

# Finding D616 (2026-12-13 04:17Z, cycle-design; confirmed by boss 04:21Z): three statements of this signed set are false

This file is NOT part of the signed set (`SHA256SUMS` here is unchanged). It records a finding against it.

`cycle_satisfiable_stmt`, `cycle_satisfiable_mapped_stmt` and `negativeControl_stmt` (D601-L2Sat-generic) are false
as signed.

Counterexample: `gb10` with one core row changed, `.FEAT_LSE2 := some false`. `SatValid chip ch` still holds, but
`MatchesChipCensus` forces `featureAt .FEAT_LSE2 = false`, and `S3RunHypsV2.memCfg` requires it to be `true`.
MTE2, MTE_STORE_ONLY, MTE4 without PAuth2, and LS64_V without LS64 fail the same way.

Cause: `SatValid` (flag 5 of the README, a placeholder) does not relate the witness core's decided features to the
feature premises of the S3 hypotheses.

Unaffected: `cycle_stmt`, `chipPart*_stmt`, `cfg_stmt`, `userReadyCycle_stmt`, `KeptCondition*`. The GB10 facts
themselves are true.

Fix (D616): a SatValid-only amendment, for Doug's re-sign. It adds the data-only field `features` over a new
`satFeatureReqs`, plus the 2 implication pairs. Until then, the three statements must not be cited as proved for a
generic chip.
