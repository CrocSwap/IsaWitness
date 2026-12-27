/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.EL0.Export
public section
/-!
# Export of the EL0 facts of the bridge

Passes on `Bridge.EL0.Export`, so that a file in `Release` can use its facts without importing it directly. An import
from outside the bridge would make that file foundational (checks C2 and C7), as for `Bridge.Export.Origins`.
-/
