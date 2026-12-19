/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Finish
public import IsaWitness.Release.Export.SveV1.S.Finish
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Step.Export.SveV1.L

public section
namespace IsaWitness.Release.InstructionOccupancy
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface.ModelFacts
set_option autoImplicit false
set_option maxRecDepth 16000

theorem loadRegister :
    Model.Run.Facts.Part1 ∧ Kit.LoadStore.Align.Facts ∧ Kit.SimdLengthQuery.Facts ∧
    Kit.Memory.Internal.AccDescASIMD.Facts ∧ ∃ (_ : State) (w : BitVec 32) (imm : Bool),
      imm = false → (w.extractLsb' 16 5).toNat ≠ 31 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, UpperWitness.sample,
    0xA4004000#32, false, fun _ => by decide⟩

theorem storeRegister :
    Model.Run.Facts.Part1 ∧ Kit.LoadStore.Align.Facts ∧ Kit.SimdLengthQuery.Facts ∧
    Kit.Memory.Internal.AccDescASIMD.Facts ∧ ∃ (_ : State) (w : BitVec 32) (imm : Bool),
      imm = false → (w.extractLsb' 16 5).toNat ≠ 31 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, UpperWitness.sample,
    0xE4004000#32, false, fun _ => by decide⟩

end IsaWitness.Release.InstructionOccupancy
