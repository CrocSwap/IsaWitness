/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairBigEndCfg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk.Part0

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

/-- The endian queries use only EL, nRW and the feature map from the read configuration. -/
private theorem bigEndCfg_of_readCfg {α : Type} {act : SailM α}
    (frame : SuccessFrame.Preserves UserView.readCfg act) :
    SuccessFrame.Preserves bigEndCfg act := by
  intro s v t ok
  exact congrArg (fun c => (c.1, c.2.1, c.2.2.2.1)) (frame s v t ok)

theorem abort_bigEndCfg (va : BitVec 64) (f : FaultRecord) :
    SuccessFrame.Preserves bigEndCfg (AArch64_Abort va f) :=
  bigEndCfg_of_readCfg (UserView.abort_readCfg va f)

theorem translate_bigEndCfg (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) :
    SuccessFrame.Preserves bigEndCfg (AArch64_TranslateAddress va acc aligned size) :=
  bigEndCfg_of_readCfg (UserView.translate_readCfg va acc aligned size)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Core.P.MemCallAcc.bigEndCfg_occ,\
  IsaWitness.ModelIface.Core.P.MemCallAcc.abort_bigEndCfg,\
  IsaWitness.ModelIface.Core.P.MemCallAcc.translate_bigEndCfg" in
source_success_projection_frame memAtomic128_bigEndCfg :
  (fun (va : BitVec 64) (cmp op : BitVec 128) (acc : AccessDescriptor) =>
    MemAtomic va cmp op acc) using bigEndCfg

end IsaWitness.ModelIface.Core.P.MemCallAcc
end
