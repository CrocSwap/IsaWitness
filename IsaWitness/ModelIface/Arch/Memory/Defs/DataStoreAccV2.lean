/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveKinds

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- `DataStoreAcc` over the V2 kinds (decision 274: `DataKind` / `InScopeV2`, SVE included). -/
structure DataStoreAccV2 (acc : AccessDescriptor) : Prop where
  data : DataKind acc.acctype
  write : acc.write = true
  read : acc.read = false
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false

end IsaWitness.Std.Mem.Store
end
