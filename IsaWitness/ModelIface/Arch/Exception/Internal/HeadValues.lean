/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The values saved and selected before the remainder of exception entry. -/
-- CORE: relate the three successful GCS guard paths to the exact EXLOCK value.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hMF in
/-- EXLOCK is selected before EL is changed and the banked registers are saved. -/
def entryExlock (p : ProcState) (el : BitVec 2) (gcs enabled : Bool) : ProcState :=
  if gcs then { p with EXLOCK := if p.EL == el && enabled then 1#1 else 0#1 } else p

omit hMF in
/-- Exact observations at the successful head5 cut. EXLOCKEN is a source query on the
same-level GCS arm and is unused on the other arms. -/
def Head5Values (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (from32 : Bool) (vo : Int) (spsr : BitVec 64) (s t : State) : Prop :=
  head5 el rec ret off false from32 vo spsr s = .ok () t →
  ∃ gcs enabled : Bool,
    Query (HaveGCS ()) s gcs ∧
    (gcs = true → s.regs.PSTATE.EL = el → QueryD (GetCurrentEXLOCKEN ()) s enabled) ∧
    el ≠ 0#2 ∧
    t.regs.PSTATE =
        { entryExlock s.regs.PSTATE el gcs enabled with EL := el, nRW := 0#1, SP := 1#1 } ∧
    t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr

private theorem gcs5_values {el : BitVec 2} {s t : State} (h : gcs5 el s = .ok () t) :
    ∃ gcs enabled : Bool,
      Query (HaveGCS ()) s gcs ∧
      (gcs = true → s.regs.PSTATE.EL = el → QueryD (GetCurrentEXLOCKEN ()) s enabled) ∧
      t.regs.PSTATE = entryExlock s.regs.PSTATE el gcs enabled := by
  have feature : HaveGCS () s = .ok (featureAt s.regs .FEAT_GCS) s :=
    isFeatureImplemented_query _ _
  cases enabledGcs : featureAt s.regs .FEAT_GCS
  · rw [enabledGcs] at feature
    simp only [gcs5, Bind.bind, EStateM.bind, feature, Bool.false_eq_true, ite_false, Pure.pure,
      EStateM.pure] at h
    cases h
    exact ⟨false, false, feature, fun hf => by contradiction, rfl⟩
  · rw [enabledGcs] at feature
    by_cases same : s.regs.PSTATE.EL = el
    · obtain ⟨enabled, u, eqRun, write⟩ := gcs5_exl el s t h feature same
      have resultFrame := exl_rmte s
      rw [eqRun] at resultFrame
      have regs : u.regs = s.regs := congrArg Prod.fst resultFrame
      refine ⟨true, enabled, feature, fun _ _ => exl_queryD s s rfl enabled u eqRun, ?_⟩
      rw [write, regs]
      simp only [entryExlock, beq_iff_eq.mpr same, ite_true, Bool.true_and]
    · have cmp : (s.regs.PSTATE.EL == el) = false := beq_eq_false_iff_ne.mpr same
      have readPState : ArmFull.readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
      simp only [gcs5, Bind.bind, EStateM.bind, feature, ite_true, readPState, cmp,
        Bool.false_eq_true, ite_false] at h
      change (.ok () { s with regs := Register.PSTATE.set _ s.regs } : EStateM.Result (Sail.Error
          exception) State Unit) =
        .ok () t at h
      cases h
      exact ⟨true, false, feature, fun _ hs => (same hs).elim, by
        simp only [entryExlock, cmp, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]
        rfl⟩

theorem head5_observed (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (from32 : Bool) (vo : Int) (spsr : BitVec 64) (s t : State) :
    Head5Values el rec ret off from32 vo spsr s t := by
  intro h
  rw [head5_split] at h
  obtain ⟨_, u, gcs, tail⟩ := bind_ok h
  obtain ⟨ present, enabled, feature, gate, pstate ⟩ := gcs5_values gcs
  obtain ⟨above, written, lr, sr⟩ := tail5_vals el ret spsr u t tail
  exact ⟨present, enabled, feature, gate, above, by rw [written, pstate], lr, sr⟩

end IsaWitness.Std.Exception
