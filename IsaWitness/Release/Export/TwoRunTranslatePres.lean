/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.TranslatePres

/-!
# [X] `Release.Export.TwoRunTranslatePres`: generic translation & `FetchReady` keep across AF/DB

Public export of `rawMemOf`, `FlagStep`, `AFOnlyFlagStep`, `flagStep_refl`, `flagStep_trans`,
`afOnlyFlagStep_refl`, `afOnlyFlagStep_trans`, `flagStep_applyUpdate`, `afOnlyFlagStep_applyUpdate`,
`flagStep_applyUpdate_okResult`, `afOnlyFlagStep_applyUpdate_okResult`,
`translate_reads_eq_of_flagStep`, `translate_okResult_keep_of_flagStep`,
`translate_okResult_keep_of_afOnly`, `tablesPublic_of_flagStep`, `fetchReady_of_flagStep`,
`fetchReady_of_afOnly_mem`, and the non-degenerate D2049 witnesses `flagStep_af_flip_nonvacuous`,
`flagStep_dbm_flip_nonvacuous`, and `fetchReady_of_afOnly_mem_nonvacuous`.

`FlagStep.bits` freezes every non-flag bit of all 8-byte-aligned memory words (not just
descriptors), so `FlagStep` models flag-only memory transitions; compose with a store-frame lemma
across user `STR` steps. Not a CT0 claim.
-/
