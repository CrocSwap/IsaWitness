/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.TranslatePres

/-!
# [X] `Release.Export.TwoRunTranslatePres`: generic translation & `FetchReady` keep across AF/DB

Public export of `rawMemOf`, `FlagStep`, `AFOnlyFlagStep`, `flagStep_refl`, `flagStep_trans`,
`afOnlyFlagStep_refl`, `afOnlyFlagStep_trans`, `flagStep_applyUpdate`, `afOnlyFlagStep_applyUpdate`,
`flagStep_applyUpdate_okResult`, `afOnlyFlagStep_applyUpdate_okResult`,
`translate_reads_eq_of_flagStep`, `translate_okResult_keep_of_flagStep`,
`translate_okResult_keep_of_afOnly`, `tablesPublic_of_flagStep`, `fetchReady_of_flagStep`, and
the concrete D2049 witness `flagStep_applyUpdate_nonvacuous`.
Not a CT0 claim.
-/
