/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
public import IsaWitness.Std.Cycle.Proof.ReturnsOfNil
public import IsaWitness.Std.Cycle.Proof.S3ViewTS
public import IsaWitness.Std.Cycle.Proof.S3ProjAgree
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- A purely structural test. A form can stop the inspection at any write
followed by a suffix free of calls and raises. -/
@[expose] def ErrorOrder : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => (fp = [.bInt .SEE] ∧ ErrorOrder k) ∨ (k.Calls [] ∧ k.Raises [])
  | .bump _ k => ErrorOrder k
  | .skip _ k => ErrorOrder k
  | .peek _ k => ∀ v, ErrorOrder (k v)
  | .choose _ _ k => ∀ v, ErrorOrder (k v)
  | .test _ t e => ErrorOrder t ∧ ErrorOrder e
  | .call c k => ((∀ s, ¬ PartTakenTerm (c s)) ∧ ∀ v, ErrorOrder (k v)) ∨
      ((∀ s, PartTakenTerm (c s)) ∧ ∀ v, (k v).Calls [] ∧ (k v).Raises [])
  | .raise _ => True

theorem see_disjoint_projection :
    ∀ r ∈ Exception.Iesb.entryReadLocs ++ userLocs, ∀ l ∈ ([.bInt .SEE] : Footprint),
      UserView.LocAlg.overlap r l = false := by
  unfold Exception.Iesb.entryReadLocs userLocs
  decide +kernel

theorem ErrorOrder.quiet {p : Prog} (h : ErrorOrder p) (safe : p.DrawsSafe) :
    p.ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @PartTakenTerm := by
  induction p with
  | done | raise => exact True.intro
  | setRegs g fp fr k ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.ErrorQuiet]
    rcases h with ⟨rfl,h⟩ | ⟨hc,hr⟩
    · exact .inl ⟨see_disjoint_projection, ih h safe⟩
    · exact .inr (Prog.returns_of_nil hc hr safe)
  | bump _ _ ih | skip _ _ ih => exact ih h safe
  | peek _ _ ih => exact fun v => ih v (h v) (safe v)
  | choose _ _ _ ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.DrawsSafe] at safe
    exact fun v => ih v (h v) (safe.2 v)
  | test _ _ _ it ie =>
    simp only [ErrorOrder] at h
    simp only [Prog.DrawsSafe] at safe
    exact And.intro (it h.1 safe.1) (ie h.2 safe.2)
  | call _ _ ih =>
    simp only [ErrorOrder] at h
    simp only [Prog.ErrorQuiet]
    rcases h with ⟨nt,h⟩ | ⟨tr,h⟩
    · exact .inl ⟨nt, fun v => ih v (h v) (safe v)⟩
    · exact .inr ⟨tr, fun v => Prog.returns_of_nil (h v).1 (h v).2 (safe v)⟩

end
end IsaWitness.Std.Cycle.Proof

