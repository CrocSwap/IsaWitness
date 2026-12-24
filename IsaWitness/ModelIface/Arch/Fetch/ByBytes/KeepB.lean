/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.KeepA
public meta import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Path

/-!
# Fetch by bytes, 2b: functions beside the fetch path leave the memory unchanged

`Keep.f : MemKeep (f ..)` for the functions of levels 13 to 21. The levels are split over three
modules (`KeepA`, `KeepB`, `KeepC`) only to keep each of them short.
-/

public section
set_option Elab.async false

#keep_leaves 13 22

end
