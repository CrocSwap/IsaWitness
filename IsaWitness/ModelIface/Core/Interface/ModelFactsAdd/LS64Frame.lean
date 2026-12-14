/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk

@[expose] public section

/-! # Core.Interface.ModelFactsAdd.LS64Frame ([F], additive D785/D850)

Success-path `UserView.readCfg` frame for `MemLoad64B` (used by `Ld64b`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core IsaWitness.Std.UserView
set_option autoImplicit false

class IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts : Prop where
  memLoad64B_readCfg : ∀ (va : BitVec 64) (acc : AccessDescriptor),
      SuccessFrame.Preserves readCfg (MemLoad64B va acc)

end
