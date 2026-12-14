/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.OtherCalls
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.ModelIface.Step.Interface.S3Profile
public import IsaWitness.ModelIface.Step.Interface.S3Pac
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps

/-!
# [X] S3 V2 `OtherCallsSubDispatchers` export (D1026)

Constructs `OtherCallsSubDispatchers canon` (`profile` + `pac`) from
`ModelIface.Step.S3Profile.Facts`, `ModelIface.Step.S3Pac.Facts`,
`ModelIface.Step.S3SyncEnd.Facts`, and `ModelIface.Arch.S3El3Traps.Facts`. C9-clean.
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3OtherCallsSub
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Cycle.Proof.S3V2.OtherCalls
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3Pac

public section

private theorem runOK2_of_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      refine ⟨?_, hPost⟩
      simpa [AllowedExc] using hAllow
    | _ => exact h.elim

private theorem stepOK_of_runOK2 {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State α}
    (h : RunOK2 Is Iw E r) : StepOK Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨hAllow, hPost⟩ := h
      refine ⟨?_, hPost⟩
      simpa [AllowedExc] using hAllow
    | _ => exact h.elim

/-- D1026: discharges `OtherCallsSubDispatchers canon` (`profile` + `pac`). -/
theorem otherCallsSub (canon : InventoryWitnesses)
    [hProf : IsaWitness.ModelIface.Step.S3Profile.Facts]
    [hPac : IsaWitness.ModelIface.Step.S3Pac.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hReachInv : S3V2F.reachExec_execInv canon) :
    OtherCallsSubDispatchers canon where
  profile := fun hWd hI op hAmb => by
    obtain ⟨t, hrun, hIt⟩ := hProf.profile_ok hCfgLocal hWd hI op hAmb
    simpa only [hrun, RunOK2] using hIt
  pac := fun {W sX u} hC hW hWd ha64 hI hT op _hQ hRC => by
    obtain ⟨_, s0, _, _, _, _, _, H, hReach⟩ := hC.reach
    have hRI := hReachInv H hReach
    have hB : DataMemoryBacked sX := hRI.2.1
    have hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true := by
      intro h4
      have hfi : sX.regs.FeatureImpl = s0.regs.FeatureImpl := hRI.2.2.2
      have h4s : featureAt s0.regs .FEAT_MTE4 = true := by
        simpa only [featureAt, hfi] using h4
      have hP2s := H.mte4PAuth2 h4s
      simpa only [featureAt, hfi] using hP2s
    have hEd : EdscrPreserved12 := fun el rec ret off s t hel hCtx hQuiet hBrbe hTake =>
      hEl3.takeException_preserves_edscr el rec ret off s t
        (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hCtx hQuiet hBrbe hTake
    have hDone12 : PacEl12Done W sX (CallTaken W sX) := by
      intro v mid tE el rec hIv hKind hmr hmm hmt hel hEL hEl2 hRec hEdscr
      have hNoFar : Exception.reportsFar rec.exceptype = false := by
        rcases hKind with h | h <;> rw [h] <;> rfl
      exact Or.inl (excTakenDone_of_receipt12 hW ha64 hIv rfl rfl hIv.1.1.2.2.2.2.2
        hmr hmm hmt hel hEL hEl2 (fun h => by rw [hNoFar] at h; cases h) hRec hEdscr)
    have hEl3Cb : PacEl3Callback W sX (ExecW sX) (CallTaken W sX) := by
      intro before rec hIb hKind h3 hapi hNoPa
      have hKindLive : EntryLivenessKind rec.exceptype := by
        rw [hKind]; exact Or.inl (by simp [EntryReportKind])
      have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
        rw [hKind]; rfl
      have hNoFar : Exception.reportsFar rec.exceptype = false := by
        rw [hKind]; rfl
      have hRun := hT before (.takeException ArmFull.Functions.EL3 rec before.regs._PC 0) hIb
        (Or.inr ⟨rfl, Or.inr ⟨hKind, h3, hapi⟩, Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)
      exact stepOK_of_runOK2 (runOK2_weaken_taken (fun _ h => Or.inl h) hRun)
    exact runOK2_of_stepOK
      (hPac.pac_step hCfgLocal hS6 hEd hB hM hWd hI hRC hDone12 hEl3Cb op)

end

end IsaWitness.Export.S3OtherCallsSub
