/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.Defs
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Arch.Fetch.FetchReadAgree
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Cycle.Proof.S3Fetch

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- Transfer any fetch-view property to every successful translation alternative before
constructing the word premises. If the translation faults there is no word to check. -/
theorem RunPremises.altWord_of_fetch {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises s c acc) {P : BitVec 32 → Prop}
    (hal : s.regs._PC.toNat % 4 = 0)
    (hw : ∀ w, fetchWord? s s.regs._PC = some w → P w) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  intro alt hm pa a g p hok
  cases h.tr with
  | fault k lvl _ _ hf =>
    rw [hf alt hm] at hok
    cases hok
  | mapped scope _ allOk =>
    obtain ⟨q, _, _, _, he, hMM, -, hb⟩ := allOk alt hm
    cases he.symm.trans hok
    obtain ⟨a', _, -, ha', -, hfa, -, -⟩ := ifetchAcc_run h.hacc
    subst a'
    have hl := singleAlt c (memOf s) (accessOf acc true) s.regs._PC h.noResidual
    have hs : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
      generalize (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = l at hl hm ⊢
      cases l with
      | nil => cases hm
      | cons x xs =>
        cases xs with
        | nil => simp only [List.mem_singleton] at hm; rw [hm]
        | cons => simp at hl
    apply hw
    refine fetchWord_readWordLE s _ c _ _ scope.cfg hal ?_ hMM hb
    rw [← hfa]
    unfold okResult
    rw [hs]
    rcases alt with ⟨o, u⟩
    simp only at he
    subst he
    rfl

end
end IsaWitness.Std.Release
