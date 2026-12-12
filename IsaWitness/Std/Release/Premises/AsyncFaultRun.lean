/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

theorem RunPremises.fault_of_walk_kept (h : RunPremises s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    {kind : FaultKind} {level : Nat}
    (bad : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      alt.outcome = .fault kind level)
    (ne : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts ≠ []) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a ∧
      (∃ alt ∈ (translate c (memOf t) (accessOf a true) t.regs._PC).alts,
        alt.outcome = .fault kind level) ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf a true) t.regs._PC).alts,
        alt.outcome = .fault kind level := by
  obtain ⟨a, eq, ht⟩ := h.exists_of_walk_kept regs kept (by
    intro alt ha pa attrs g p ok
    rw [bad alt ha] at ok
    cases ok)
  refine ⟨a, eq, ht, ?_⟩
  rw [regs, eq, kept.walk]
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨⟨alt, ha, bad alt ha⟩, bad⟩

end
end IsaWitness.Std.Release

