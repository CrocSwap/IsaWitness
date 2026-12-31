/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Marks.Weaker
public import IsaWitness.Std.MemModel.Marks.SveWeaker

/-!
# Ordering marks of the memory model

An allowed execution stays allowed when the ordering marks weaken (`Weaker.consistent`)
or when more reads carry the read hazard mark (`sve_more`).
-/
