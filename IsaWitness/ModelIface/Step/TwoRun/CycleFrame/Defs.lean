/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The encoding and word `userPrefix` draws (fixed labels 7637 / 7638). -/
noncomputable def prefixDrawn (cs : oracleChoiceSource.α) : __InstrEnc × BitVec 32 :=
  ([__InstrEnc.__A64, __InstrEnc.__A32, __InstrEnc.__T16, __InstrEnc.__T32].get
      (oracleChoiceSource.chooseAt
        (Primitive.fin [__InstrEnc.__A32, __InstrEnc.__T16, __InstrEnc.__T32].length)
        ((ChoiceLabel.site 7637).child 0) cs),
    oracleChoiceSource.chooseAt (Primitive.bitvector 32) (ChoiceLabel.site 7638) cs)

/-- The register update of `userFetchAddr`. -/
def fetchAddrSet (r : Regs) : Regs :=
  { r with ShouldAdvanceIT := false, ShouldAdvanceSS := true }

/-- The footprint of `fetchAddrSet`. -/
def fetchAddrFp : Footprint := [.field .ShouldAdvanceIT, .field .ShouldAdvanceSS]

end IsaWitness.ModelIface.Step.TwoRun
