/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane

@[expose] public section
namespace IsaWitness.ModelIface.Step.Export.UserTriplePut
open IsaWitness.Std.LdstKit
set_option autoImplicit false

theorem putZero (hi lo : BitVec 64) :
    structureElemPut ⟨true,.double⟩ 0 (hi +++ lo) 0#64 = hi +++ 0#64 := by
  change Sail.BitVec.updateSubrange' (hi +++ lo) 0 64 0#64 = _
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Sail.BitVec.updateSubrange', BitVec.shiftLeft_zero, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_append, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hk, decide_true]
  by_cases low : k < 64 <;> simp [low]

end IsaWitness.ModelIface.Step.Export.UserTriplePut
end
