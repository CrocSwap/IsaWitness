/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15Debug

/-!
# `ModelIface.Arch.Export.MemReadOkFrame15`: strict 19-location OK-path frame for `Mem_read`

Re-exports `memReadOkWrites15` (19 non-architectural / async-tag-fault locations: `RC`,
`SPESample*`, `EDWAR`, `GICC_CTLR`, `InGuardedPage`, `__GIC_Active`, `__GIC_Pending`,
`TFSRE0_EL1`, `TFSR_EL1`, `TFSR_EL2`, `TFSR_EL3`), `memRead_ok15_agree`, and
`memReadP_ok15_agree`. Disjoint from `cfgLocs`, `midLocs`, `_EDSCR`, `DLR_EL0`, `DSPSR_EL0`,
`MDCCSR_EL0`, `__ThisInstrEnc`, and `PSTATE`.
-/
