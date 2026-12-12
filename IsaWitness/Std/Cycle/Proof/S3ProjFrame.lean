/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.Arch.Exception.Internal.RestoreAlg
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-!
# The projected user registers at a call state (pipeline D367 entry subpiece, burn-5)

`projRegs_of_execInvW`: a call state `u` of a run from `sX` (`ExecInvW W sX u`) has the projected registers of `sX` when
the footprint `W` misses every location `projRegs` reads (`projInert`, decidable on concrete footprints). With
pipeline's `projRegs_of_reachExec` this gives `projRegs u = projRegs s` back to the cycle start. Method of pipeline's
`entryKept_restore` (EntryKept).
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Locations `projRegs` does not read. -/
@[expose] def projInert : Loc → Bool
  | .gpr _ | .z _ | .vlow _ | .nzcv => false
  | .field .SP_EL0 | .field .FPCR | .field .FPSR | .field ._PC => false
  | .pstate f => decide (f ≠ .EL)
  | .bBitVec_64 k => decide (k ≠ .TPIDR_EL0 ∧ k ≠ .TPIDRRO_EL0 ∧ k ≠ .ELR_EL1 ∧ k ≠ .ELR_EL2 ∧ k ≠ .ELR_EL3 ∧
      k ≠ .SPSR_EL1 ∧ k ≠ .SPSR_EL2 ∧ k ≠ .SPSR_EL3)
  | _ => true

theorem projRegs_copy (l : Loc) (src : Regs) (u : State) (h : projInert l = true) :
    projRegs { u with regs := l.copy src u.regs } = projRegs u := by
  cases l with
  | field f => cases f <;> first | rfl | cases h
  | gpr => cases h
  | z => cases h
  | vlow => cases h
  | nzcv => cases h
  | pstate f =>
    simp only [projInert, decide_eq_true_eq] at h
    cases f <;> first | rfl | exact absurd rfl h
  | bBitVec_64 k =>
    simp only [projInert, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp [projRegs, elrAt, spsrAt, Loc.copy, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
      Ne.symm h6, Ne.symm h7, Ne.symm h8]
  | _ => rfl

theorem projRegs_restore (fp : Footprint) (src : Regs) (u : State) (h : fp.all projInert = true) :
    projRegs { u with regs := fp.restore src u.regs } = projRegs u := by
  induction fp generalizing u with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [Exception.restore_cons]
    have := ih { u with regs := l.copy src u.regs } h.2
    simp only at this
    rw [this, projRegs_copy _ _ _ h.1]

/-- **The call state has the projected registers of the run's start** (for a projection-inert footprint). -/
theorem projRegs_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (h : W.all projInert = true) :
    projRegs u = projRegs sX := by
  have h2 : W.restore sX.regs u.regs = sX.regs := hI.2
  have := projRegs_restore W sX.regs u h
  rw [← this]
  exact projRegs_congr h2

end

end IsaWitness.Std.Cycle.Proof
