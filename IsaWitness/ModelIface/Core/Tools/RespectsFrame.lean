module
public import IsaWitness.ModelIface.Core.Interface.Summary
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public section
/-!
# IsaWitness.ModelIface.Core.Tools.RespectsFrame ([T], l6-2 ProvidedFrame)

A frame summary gives the v10 frame shapes. If `Respects σ m` holds, the projection reads only
locations `ls` outside `σ.wmask`, and the projection depends only on the registers at `ls`, then
`m` preserves the projection. This holds for every result (`ObservationFrame.Preserves`) and for
successful results (`SuccessFrame.Preserves`). Step's frame commands become citations of these
lemmas together with a summary fact, so no generator interprets the model.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.Core.Tools.RespectsFrame

open IsaWitness.ModelIface in
/-- The registers at `ls` are unchanged by every run of `m`. -/
theorem agree_of_respects {α : Type} {σ : FnSummary} {m : SailM α} {ls : List Loc}
    (hR : Respects σ m) (hout : ∀ l ∈ ls, OutsideMask σ.wmask l) (s : St) :
    Agree ls s.regs (resultState (m s)).regs := fun l hl =>
  (hR s).1 l (hout l hl) l (List.mem_singleton_self l)

/-- Every result preserves a projection that depends only on registers `ls` which every run leaves
unchanged (the shape of burn-5's `FrameFacts.frame_F` fields, D664). -/
theorem preserves_of_agree {α ρ : Type} {m : SailM α} {ls : List Loc} {proj : St → ρ}
    (hA : ∀ s : St, Agree ls s.regs (resultState (m s)).regs)
    (hp : ∀ s t : St, Agree ls s.regs t.regs → proj s = proj t) :
    Kit.Core.ObservationFrame.Preserves proj m := by
  intro s
  have h := hp s _ (hA s)
  cases e : m s <;> simp only [e, resultState] at h <;>
    simp only [Kit.Core.ObservationFrame.stateOf, h]

/-- Every successful result preserves a projection that depends only on unchanged registers. -/
theorem successPreserves_of_agree {α ρ : Type} {m : SailM α} {ls : List Loc} {proj : St → ρ}
    (hA : ∀ s : St, Agree ls s.regs (resultState (m s)).regs)
    (hp : ∀ s t : St, Agree ls s.regs t.regs → proj s = proj t) :
    Kit.Core.SuccessFrame.Preserves proj m := by
  intro before value after e
  have h := hp before _ (hA before)
  simp only [e, resultState] at h
  exact h.symm

open IsaWitness.ModelIface in
/-- Every result preserves a projection that reads only unwritten registers. -/
theorem preserves_of_respects {α ρ : Type} {σ : FnSummary} {m : SailM α} {ls : List Loc}
    {proj : St → ρ} (hR : Respects σ m) (hout : ∀ l ∈ ls, OutsideMask σ.wmask l)
    (hp : ∀ s t : St, Agree ls s.regs t.regs → proj s = proj t) :
    Kit.Core.ObservationFrame.Preserves proj m := by
  intro s
  have h := hp s _ (agree_of_respects hR hout s)
  cases e : m s <;> simp only [e, resultState] at h <;>
    simp only [Kit.Core.ObservationFrame.stateOf, h]

open IsaWitness.ModelIface in
/-- Every successful result preserves a projection that reads only unwritten registers. -/
theorem successPreserves_of_respects {α ρ : Type} {σ : FnSummary} {m : SailM α} {ls : List Loc}
    {proj : St → ρ} (hR : Respects σ m) (hout : ∀ l ∈ ls, OutsideMask σ.wmask l)
    (hp : ∀ s t : St, Agree ls s.regs t.regs → proj s = proj t) :
    Kit.Core.SuccessFrame.Preserves proj m := by
  intro before value after e
  have h := hp before _ (agree_of_respects hR hout before)
  simp only [e, resultState] at h
  exact h.symm

end IsaWitness.ModelIface.Core.Tools.RespectsFrame
