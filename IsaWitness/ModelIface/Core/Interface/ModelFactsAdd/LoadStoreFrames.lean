/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk

@[expose] public section

/-! # Core.Interface.ModelFactsAdd.LoadStoreFrames ([F], additive D785/D850)

Success-path `UserView.readCfg` frames for `AuthDA` and `AuthDB` (used by `Ldra`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core IsaWitness.Std.UserView
set_option autoImplicit false

class IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts : Prop where
  authDA_ok_readCfg : ∀ (x y : BitVec 64) (c : Bool),
      SuccessFrame.Preserves readCfg (AuthDA x y c)
  authDB_ok_readCfg : ∀ (x y : BitVec 64) (c : Bool),
      SuccessFrame.Preserves readCfg (AuthDB x y c)

end
