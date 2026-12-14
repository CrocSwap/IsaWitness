/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs

@[expose] public section

/-! # Core.Interface.ModelFactsAdd.PairBigEndCfg ([F], additive D785/D850)

Success-path 3-field `bigEndCfg` frames for `MemAtomic` (128-bit) and
`AArch64_SetExclusiveMonitors` (used by `Atomic128` and `ExclPairLoad`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core
set_option autoImplicit false

namespace IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg

def bigEndCfg (s : State) := (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl)

class Facts : Prop where
  memAtomic128_bigEndCfg : ∀ (va : BitVec 64) (cmp op : BitVec 128) (acc : AccessDescriptor),
      SuccessFrame.Preserves bigEndCfg (MemAtomic va cmp op acc)
  setExcl_bigEndCfg : ∀ (va : BitVec 64) (size : Int),
      SuccessFrame.Preserves bigEndCfg (AArch64_SetExclusiveMonitors va size)

end IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg
end
