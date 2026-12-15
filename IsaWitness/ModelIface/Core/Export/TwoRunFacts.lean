/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! # `Core.Export.TwoRunFacts`: the location-algebra facts of the two-run rules (D1634) -/

public section
namespace IsaWitness.ModelIface.Core.Export.TwoRunFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

private theorem single {l : Loc} {a b : Regs} (h : UserView.LocAlg.AgreeAt l a b) :
    Agree [l] a b := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact h

instance : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts where
  agree_symm h := single (UserView.LocAlg.agreeAt_symm (h _ (List.mem_singleton_self _)))
  agree_trans h₁ h₂ := single (UserView.LocAlg.agreeAt_trans (h₁ _ (List.mem_singleton_self _))
    (h₂ _ (List.mem_singleton_self _)))
  agree_of_frames fr _ h r := SummaryPhase0.agree_of_frames fr h r

end IsaWitness.ModelIface.Core.Export.TwoRunFacts
