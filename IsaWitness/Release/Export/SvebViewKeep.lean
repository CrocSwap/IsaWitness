/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebSiteFrame
import IsaWitness.Cycle.Export.L6ReadMap
import IsaWitness.ModelIface.Arch.Export.L6ReadFrame

/-!
# The card's view across `TakenInv`: wrappers (lessThanBit V3)

`readDesc_of_taken`, `dom_of_taken` and `cfgAt_sameHalf` restate `L3A.read_map_taken`'s first
half, `TakenInv`'s domain clause and `UserView.cfgAt_sameVARange`, so the card cites one Sveb
export instead of the L6 proof modules.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Release.Export.SvebViewKeep
set_option autoImplicit false

/-- Read/descriptor separation along `TakenInv` with the configuration kept. -/
theorem readDesc_of_taken [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : Cycle.TakenInv s e) (hc : ∀ x, cfgAt e x = cfgAt s x)
    (h : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint e :=
  (IsaWitness.Cycle.Proof.L6.L3A.read_map_taken ti hc).1 h

/-- Memory that is present stays present along `TakenInv`. -/
theorem dom_of_taken {s e : State} (ti : Cycle.TakenInv s e) (a : Nat)
    (h : (s.mem.get? a).isSome) : (e.mem.get? a).isSome :=
  ti.2.2.2 a h

/-- The walk configuration is the same for two addresses in the same VA half. -/
theorem cfgAt_sameHalf (s : State) (va vb : BitVec 64) (h : va.getLsbD 55 = vb.getLsbD 55) :
    cfgAt s va = cfgAt s vb :=
  IsaWitness.Std.UserView.cfgAt_sameVARange s va vb h

end IsaWitness.Release.Export.SvebViewKeep
