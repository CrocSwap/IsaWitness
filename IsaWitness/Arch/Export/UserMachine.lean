/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.AccessEvent
public import IsaWitness.Arch.Interface.UserTranslation

public section
namespace IsaWitness.Arch.Export.UserMachine
export IsaWitness.Std.AccessEvent
  (DataKind readsPA writesPA isSyncAccess instrWord ldarStlrClass SyncAccessAt)
export IsaWitness.Std.UserTranslation (readTranslation fetchTranslation okAttrs)
end IsaWitness.Arch.Export.UserMachine
end
