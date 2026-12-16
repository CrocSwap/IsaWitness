/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! # `Core.Export.InstrFrameFacts`: the restore-agreement facts of the cycle frame (D1716) -/

public section
namespace IsaWitness.ModelIface.Core.Export.InstrFrameFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

private theorem of_restore {fp : Footprint} {a b : Regs} (hr : Footprint.restore fp a b = a)
    {l : Loc} (h : ∀ w ∈ fp, w.overlaps l = false) : Agree [l] a b := by
  have h1 : Agree [l] b (Footprint.restore fp a b) := SummaryPhase0.agree_restore fp b h
  rw [hr] at h1
  have h2 : UserView.LocAlg.AgreeAt l b a := h1 l (List.mem_singleton_self l)
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact UserView.LocAlg.agreeAt_symm h2

instance : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts where
  agree_refl := SummaryPhase0.agree_refl
  agree_trans h₁ h₂ := SummaryPhase0.agree_trans h₁ h₂
  agree_of_restore hr _ h := of_restore hr h

end IsaWitness.ModelIface.Core.Export.InstrFrameFacts
