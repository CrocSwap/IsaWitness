/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCompose
import all IsaWitness.Std.UserView.ProjStep.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- The entire execution has one cut in the flat byte log. On abort the real
log omits the failed call, so the continuation and all positions are indexed
by the flat execution. -/
theorem CutCoupled.ordered {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f : State}
    (h : CutCoupled H A W p s f) :
    OrderedCut s (Prog.runWith (fun c => c.run) p s) (accLogR H A p f) (writeLogR H W p f) := by
  induction p generalizing s f with
  | done =>
    simp only [Prog.runWith, accLogR, writeLogR, OrderedCut]
    exact MemDoneCut.empty rfl (fun _ _ _ x => x)
  | setRegs g fp frames k ih =>
    simp only [CutCoupled] at h
    simp only [Prog.runWith, accLogR, writeLogR]
    exact OrderedCut.before h.1 (ih h.2)
  | bump site k ih =>
    simp only [CutCoupled] at h
    simp only [Prog.runWith, accLogR, writeLogR]
    exact OrderedCut.before h.1 (ih h.2)
  | skip ks k ih =>
    simp only [CutCoupled] at h
    simp only [Prog.runWith, accLogR, writeLogR]
    exact OrderedCut.before h.1 (ih h.2)
  | peek g k ih =>
    simp only [CutCoupled] at h
    simp only [Prog.runWith, accLogR, writeLogR, ← h.1]
    exact ih _ h.2
  | choose site u k ih =>
    simp only [CutCoupled] at h
    obtain ⟨v, t, g, hr, hf, hd, hc⟩ := h
    simp only [Prog.runWith, accLogR, writeLogR, hr, hf]
    exact OrderedCut.before hd (ih v hc)
  | test c t e it ie =>
    simp only [CutCoupled] at h
    obtain ⟨eq, hc⟩ := h
    simp only [Prog.runWith, accLogR, writeLogR, ← eq]
    by_cases b : c s = true
    · rw [if_pos b] at hc
      simpa only [b, ↓reduceIte] using it hc
    · rw [if_neg b] at hc
      simpa only [b, Bool.false_eq_true, ↓reduceIte] using ie hc
  | call c k ih =>
    simp only [CutCoupled] at h
    obtain ⟨v, g, hf, ⟨t, hr, hd, hc⟩ | ⟨t, n, wr, hr, ha, suffix, hw⟩⟩ := h
    · simp only [Prog.runWith, accLogR, writeLogR, hf, hr]
      exact OrderedCut.prepend hd (ih v hc)
    · simp only [Prog.runWith, accLogR, writeLogR, hf, hr, OrderedCut]
      refine ⟨trivial, n, wr, ha.suffix _, suffix ++ writeLogR H W (k v) g, ?_⟩
      rw [← hw, List.append_assoc]
  | raise => simp only [CutCoupled] at h

end
end IsaWitness.Std.Leak
