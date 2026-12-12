/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.Release.Premises.ResetRun
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Release.Premises.Defs
import all IsaWitness.Std.Cycle.Defs.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

/-- Oracle-filled fields may differ. The translated access agrees. -/
theorem WalkBytesKept.fetchAcc (kept : WalkBytesKept s t va acc c)
    (regs : t.regs = s.regs) (desc : ifetchAcc s = some acc) (sc : InScope s va acc c) :
    ∃ a, ifetchAcc t = some a ∧ accessOf a true = accessOf acc true ∧ InScope t va a c := by
  have scope := kept.scope sc regs
  obtain ⟨valid, ns⟩ := scope_security scope
  obtain ⟨a, actual, fields⟩ := ifetchAcc_scoped scope.execEL0 scope.noA32 scope.aa64el0
    scope.aarch64 valid ns
  obtain ⟨found, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run desc
  have kind : found.acctype = .AccessType_IFETCH := by
    have h := congrArg Access.fetch access
    change (found.acctype == .AccessType_IFETCH) = true at h
    cases typ : found.acctype
    all_goals first | rfl | (rw [typ] at h; change false = true at h; contradiction)
  refine ⟨a, actual, fields.access.trans access.symm, ?_⟩
  exact { scope with
    el0 := fields.el
    nonsecure := fields.ss
    kind := .inr (.inl fields.kind)
    plain := fields.plain
    s1on := by rw [fields.kind, ← kind]; exact scope.s1on
    curSS := by rw [fields.ss, ← scope.nonsecure]; exact scope.curSS
    descMem := by rw [fields.access, ← access]; exact scope.descMem }

theorem RunPremises.exists_of_walk_kept (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
        ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.tr <;> assumption
  obtain ⟨a, ha, eq, scopeT⟩ := kept.fetchAcc regs h.hacc sc
  refine ⟨a, eq, ?_⟩
  refine ⟨by rw [regs]; exact h.el0, by rw [regs]; exact h.aarch64,
    by rw [regs]; exact h.seeClean, by rw [regs]; exact h.noTx, ha, ?_, ?_,
    by rw [regs]; exact h.hnoReset, by rw [regs]; exact h.hnoIllegal⟩
  · rw [regs]
    cases h.tr with
    | mapped scope mem ok =>
      refine .mapped scopeT (Store.memPremises_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      intro alt halt
      obtain ⟨pa, a, g, p, e, mm, fit, _⟩ := ok alt halt
      exact ⟨pa, a, g, p, e, mm, fit, code alt halt pa a g p e⟩
    | fault k l scope mem fault =>
      refine .fault k l scopeT (Store.memPremises_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      exact fault
  · rw [regs, eq, kept.walk]
    exact h.noResidual
end
end IsaWitness.Std.Release

