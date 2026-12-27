/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public section
/-!
# Export of the facts that EL0 data and page table walks touch different bytes

Passes on `Bridge.WalkDisj.Export`, so that a file in `Release` can use its facts without importing it directly. An
import from outside the bridge would make that file foundational (checks C2 and C7), as for `Bridge.Export.Origins`.
-/
