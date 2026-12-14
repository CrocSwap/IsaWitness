/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairBigEndCfg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Core.P: success-path `bigEndCfg` frame of `MemAtomic` (128-bit). -/

public section
namespace IsaWitness.ModelIface.Core.P.MemCallAcc

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
open IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg (bigEndCfg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem bigEndCfg_occ (site : Nat) :
    SuccessFrame.Preserves bigEndCfg (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s a t h; cases h; rfl

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Core.P.MemCallAcc.bigEndCfg_occ" in
source_success_projection_frame memAtomic128_bigEndCfg :
  (fun (va : BitVec 64) (cmp op : BitVec 128) (acc : AccessDescriptor) =>
    MemAtomic va cmp op acc) using bigEndCfg

end IsaWitness.ModelIface.Core.P.MemCallAcc
end
