/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Export
public section
/-!
# D2758 / D2782: AX-bridge export for EL0 event-origin theorems (`__TopLevel` / `machineTop`)

Export root for `memmodel-bridge` re-exporting `Origins.Export` (`orig_topLevel_oel0Fetch` and
`machineTop_hwISA_origins_supply`) so `IsaWitness.Release.Export.OriginsTop` can discharge
`OriginsSupply` without making `WalkDisj.Origins.Export` foundational (C2/C7/C8).
-/
