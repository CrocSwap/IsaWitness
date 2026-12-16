/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.TablesPres

/-!
# [X] `Release.Export.TwoRunTablesPres`: `TablesPublic` AF/DBM preservation (D1678)

Re-exports `applyUpdate_get?_agree`, `cfgAt_with_mem`, and `tablesPublic_applyUpdate`
(preservation of `TablesPublic` across hardware AF/DBM leaf descriptor updates, unconditional
given uniform walk endianness (`hee`)).
-/
