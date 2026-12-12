/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

/-- Equality of the stored bytes at the old walk's descriptor addresses.
Option equality retains the distinction between missing and zero bytes. -/
def WalkBytesKept (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
    ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

theorem WalkBytesKept.walk (h : WalkBytesKept s t va acc c) :
    translate c (memOf t) (accessOf acc true) va = translate c (memOf s) (accessOf acc true) va := by
  apply readSetLocal
  intro a ha i hi
  have e := h a ha i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]

theorem WalkBytesKept.scope {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = s.regs) (h : WalkBytesKept s t va acc c) : InScope t va acc c := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_same_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_same_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by simpa only [regs, runVal_same_regs (gde_det s) regs,
      runVal_same_regs (halt_det s) regs] using scope.debugQuiet
    descMem := ?_ }
  rw [h.walk]
  intro a ha i hi
  rw [h a ha i hi]
  exact scope.descMem a ha i hi

theorem RunPremises.of_walk_kept (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (ha : ifetchAcc t = some acc) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
        ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) :
    RunPremises t c acc := by
  refine ⟨by rw [regs]; exact h.el0, by rw [regs]; exact h.aarch64,
    by rw [regs]; exact h.seeClean, by rw [regs]; exact h.noTx, ha, ?_, ?_,
    by rw [regs]; exact h.hnoReset, by rw [regs]; exact h.hnoIllegal⟩
  · rw [regs]
    cases h.tr with
    | mapped scope mem ok =>
      refine .mapped (kept.scope scope regs) (Store.memPremises_regs mem h.el0 regs) ?_
      rw [kept.walk]
      intro alt halt
      obtain ⟨pa, a, g, p, e, mm, fit, _⟩ := ok alt halt
      exact ⟨pa, a, g, p, e, mm, fit, code alt halt pa a g p e⟩
    | fault k l scope mem fault =>
      refine .fault k l (kept.scope scope regs) (Store.memPremises_regs mem h.el0 regs) ?_
      rw [kept.walk]
      exact fault
  · rw [regs, kept.walk]
    exact h.noResidual
end
end IsaWitness.Std.Release

