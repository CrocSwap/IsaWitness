/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Translate

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Mem.CallFootprintFrames
namespace IsaWitness.ModelIface.Arch
set_option autoImplicit false
set_option maxRecDepth 8192

private theorem outsideOfAll (l : Loc)
    (h : memCallWrites.all (fun w => !w.overlaps l) = true) :
    ∀ w ∈ memCallWrites, w.overlaps l = false :=
  fun w hw => by simpa using List.all_eq_true.mp h w hw

/-- The memory call footprint excludes both feature selection and SPE sampling state. -/
theorem readCtrlAfterWalk [IsaWitness.ModelIface.ModelFacts.ForArch]
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    {s t : State} {ad : AddressDescriptor}
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    t.regs.FeatureImpl = s.regs.FeatureImpl ∧
    Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := by
  have hp := translate_outside va acc aligned size s
  rw [h] at hp
  change memOutside t = memOutside s at hp
  have feat := congrArg Regs.FeatureImpl (congrFun hp ⟨.field .FeatureImpl, outsideOfAll _ rfl⟩)
  have spe := congrArg Register.SPESampleInFlight.get
    (congrFun hp ⟨.bBool .SPESampleInFlight, outsideOfAll _ rfl⟩)
  exact ⟨feat, spe⟩

end IsaWitness.ModelIface.Arch
