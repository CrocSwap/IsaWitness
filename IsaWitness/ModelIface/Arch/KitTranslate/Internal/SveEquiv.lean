/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate
set_option autoImplicit false

/-- THE EQUIVALENCE over the V2 scope (decision 274): `TranslateEquiv` with `InScopeV2` (SVE
  accesses included). -/
def TranslateEquivV2 : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (c : Cfg),
    InScopeV2 s va acc c →
    let r := translate c (memOf s) (accessOf acc aligned) va
    match AArch64_TranslateAddress va acc aligned size s with
    | .ok ad s' =>
      ∃ alt ∈ r.alts,
        Agrees s va acc c alt.outcome ad ∧ RegsAfter acc r s s' ∧
        s'.mem = applyUpdate c.ee s.mem alt.update ∧
        memAccesses (s'.events.toList.drop s.events.size) = accessesOf r alt.update ∧
        s'.events.toList.take s.events.size = s.events.toList ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
    | .error _ _ => False

end IsaWitness.Std.Translate
end
