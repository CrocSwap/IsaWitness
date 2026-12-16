/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.TstateMdscr

/-!
# [X] `ModelIface.Arch.Export.MemReadOkTm`: OK-path framing for `TSTATE`, `MDSCR_EL1`, and walks

Re-exports unconditional OK-path `SuccessFrame.Preserves` facts for `Mem_read` and `Mem_read__1`
(Phase C M1a P1):
* `memRead_tm`, `memReadP_tm`: `TSTATE` and `MDSCR_EL1` are never written on any `.ok` return.
* `fullTranslate_cfg5`, `gpc_cfg5`, and the non-debug leaves: all 5 `cfgLocs` overlaps
  (`TSTATE`, `MDSCR_EL1`, `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, `__num_ctx_breakpoints`) are
  unconditionally preserved on every `.ok` return outside `AArch64_CheckDebug`.
-/
