/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Kit.UserView
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import IsaWitness.Std.Model.UserView.LocAlg

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- User registers outside the banked PC/status and the separately framed low vector lanes. -/
@[expose] def entryKept (r : Regs) :=
  (r.SP_EL0, r.gpr, r.FPCR, r.FPSR, r.bank_BitVec_64 .TPIDR_EL0, r.bank_BitVec_64 .TPIDRRO_EL0)

@[expose] def entryInert : Loc → Bool
  | .gpr _ | .field .SP_EL0 | .field .FPCR | .field .FPSR => false
  | .bBitVec_64 k => decide (k ≠ .TPIDR_EL0 ∧ k ≠ .TPIDRRO_EL0)
  | _ => true

private theorem entryKept_copy (l : Loc) (s t : Regs) (h : entryInert l = true) :
    entryKept (l.copy s t) = entryKept t := by
  cases l with
  | field f => cases f <;> first | rfl | cases h
  | gpr => cases h
  | bBitVec_64 k =>
    simp only [entryInert, decide_eq_true_eq] at h
    simp [entryKept, Loc.copy, Ne.symm h.1, Ne.symm h.2]
  | _ => rfl

private theorem entryKept_restore (fp : Footprint) (s t : Regs) (h : fp.all entryInert = true) :
    entryKept (fp.restore s t) = entryKept t := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [Exception.restore_cons, ih _ h.2, entryKept_copy _ _ _ h.1]

theorem entryKept_of_receipt {el : BitVec 2} {extra : Footprint} {s t : Regs}
    (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (hx : extra.all entryInert = true)
    (h : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ extra))).restore s t = s) :
    entryKept t = entryKept s := by
  refine (entryKept_restore _ s t ?_).symm.trans (congrArg entryKept h)
  have he : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ extra))) =
      entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe) ++ extra := by
    simp only [entryFootprint, List.append_assoc]
  rw [he, List.all_append, hx, Bool.and_true]
  rcases hel with rfl | rfl | rfl <;> decide +kernel

end
end IsaWitness.Std.Release
