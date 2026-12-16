/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.MemReadOk

/-!
# [X] `ModelIface.Arch.Export.MemReadOkFrame`: OK-path register frame for `Mem_read` / `Mem_read__1`

Re-exports `memReadOkWrites`, `memRead_ok_agree`, and `memReadP_ok_agree` (Phase C M1a P2):
under debug-count initialization (`NUM_BREAKPOINTS ≠ -1`, `NUM_WATCHPOINTS ≠ -1`,
`__num_ctx_breakpoints ≠ -1`), every `.ok` return of `Mem_read` or `Mem_read__1` writes only
within `memReadOkWrites` (`memCallWrites` minus the 5 `cfgLocs` overlaps `TSTATE`, `MDSCR_EL1`,
`NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, `__num_ctx_breakpoints`).
-/
