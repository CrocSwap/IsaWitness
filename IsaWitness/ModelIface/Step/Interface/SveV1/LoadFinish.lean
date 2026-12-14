/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1

def loadFinish (w : BitVec 32) (imm : Bool) (vl : Nat) : Prog :=
  if imm then
    Ld1bBi.finish ⟨w.extractLsb' 16 4, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩ vl
  else
    Ld1bBr.finish ⟨w.extractLsb' 16 5, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩ vl

end IsaWitness.Std.SveV1
