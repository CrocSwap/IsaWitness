/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
import IsaWitness.ModelIface.Arch.Exception.Internal.S3El3TrapHandoffs
import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose

public section
/-! [X] (D899): exports `ModelIface.Arch.S3El3Traps.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3El3Traps
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.ModelIface.Arch.S3El3Traps

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open] :
    IsaWitness.ModelIface.Arch.S3El3Traps.Facts where
  el3_fpAccessTrap_taken u hUser hOff hCfg hNoTme hNoRme hEnc h3 := by
    obtain ⟨rec, before, same, hKind, hNoPa, hRoute⟩ :=
      fpAccessTrap3_handoff u hUser.aarch64 hUser.aa64el0
    have hKL : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact (IsaWitness.Std.Exception.entryLivenessKind_iff _).2 (by simp)
    obtain ⟨t, hT, hRec, hEd⟩ := takeException3_taken rec u.regs._PC 0 u before same
      hUser hOff hCfg hNoTme hNoRme hEnc h3 (Or.inl hKL) hNoPa
    exact ⟨rec, u.regs._PC, 0, t, hRoute.trans hT, hRec, by rw [hKind]; rfl, hEd⟩
  el3_systemAccessTrap7_taken u hUser hOff hCfg hNoTme hNoRme hEnc h3 := by
    obtain ⟨rec, before, same, hKind, hNoPa, hRoute⟩ :=
      systemAccessTrap3_7_handoff u hUser.el0 h3 hUser.aarch64 hUser.aa64el0
    have hKL : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact (IsaWitness.Std.Exception.entryLivenessKind_iff _).2 (by simp)
    obtain ⟨t, hT, hRec, hEd⟩ := takeException3_taken rec u.regs._PC 0 u before same
      hUser hOff hCfg hNoTme hNoRme hEnc h3 (Or.inl hKL) hNoPa
    exact ⟨rec, u.regs._PC, 0, t, hRoute.trans hT, hRec, by rw [hKind]; rfl, hEd⟩
  el3_takeException_taken rec ret off u hUser hOff hCfg hNoTme hNoRme hEnc h3 hKL hNoPa :=
    takeException3_taken rec ret off u u ⟨rfl, rfl, rfl, rfl⟩
      hUser hOff hCfg hNoTme hNoRme hEnc h3 hKL hNoPa
  reads_transport_agree := IsaWitness.Std.Exception.Iesb.reads_transport_agree
  restore_compose_dedup X el hX hXn hdisj hnodup s e t h1 h2 := by
    let efp := IsaWitness.Std.Exception.entryFootprint el
      (IsaWitness.Std.Exception.Iesb.entrySub.sve ++
       IsaWitness.Std.Exception.Iesb.entrySub.brbe ++
       IsaWitness.Std.Exception.Iesb.entrySub.spe)
    let dfp := X.filter (fun l => decide (l ∉ efp))
    have hsub : X ⊆ efp ++ dfp := by
      intro l hl
      by_cases h : l ∈ efp
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨hl, by simpa using h⟩)
    have hse := IsaWitness.Std.Exception.restore_mono X hXn _ hsub hdisj s e h1
    have het := IsaWitness.Std.Exception.restore_mono _
      (hnodup.sublist (List.sublist_append_left _ _)) _
      (List.subset_append_left _ _) hdisj e t h2
    have hL := IsaWitness.Std.Exception.restore_trans hdisj s e t hse het
    rw [IsaWitness.Std.Exception.restore_append] at hL ⊢
    have hp : X.Perm (dfp ++ X.filter (fun l => !decide (l ∉ efp))) :=
      (List.filter_append_perm _ X).symm
    rw [IsaWitness.Std.Exception.restore_perm hp hX, IsaWitness.Std.Exception.restore_append,
      hL, IsaWitness.Std.Exception.restore_self]
  takeException_preserves_edscr el rec ret off s t hel hc hq hNoBrbe hrun :=
    takeException_preserves_edscr el hel rec ret off s t hc hq hNoBrbe hrun

end IsaWitness.Export.S3El3Traps
