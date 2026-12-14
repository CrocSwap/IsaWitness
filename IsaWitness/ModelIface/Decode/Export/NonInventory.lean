/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Interface.NonInventory
public import IsaWitness.ModelIface.Decode.Defs.NonInventoryData

public section

/-! [X] (D925/D928, Release input) Supplies the concrete `NonInventoryData` instance from non-[F]
`ModelIface.Decode.Defs.NonInventoryData`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.NonInventory

@[instance_reducible] def instNonInventoryData : IsaWitness.Std.Cycle.NonInventoryData :=
  IsaWitness.Std.Cycle.nonInventoryDataInst

instance : IsaWitness.Std.Cycle.NonInventoryData := instNonInventoryData

end IsaWitness.Export.NonInventory
