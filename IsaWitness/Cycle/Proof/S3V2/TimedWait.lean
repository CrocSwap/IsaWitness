/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps

/-! # S3V2 `timedWait_runOK2_el3` (D899)

Discharges `S3V2Top.Leaves.timedWait_runOK2_el3` from `ModelIface.Step.S3TimedWait.Facts`,
`ModelIface.Step.S3SyncEnd.Facts`, and `ModelIface.Arch.S3El3Traps.Facts`. C9-clean.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves

namespace IsaWitness.Cycle.Proof.S3V2.TimedWait
set_option autoImplicit false

private theorem runOK2_of_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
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
    {r : EStateM.Result (Sail.Error exception) State α}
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

/-- D899: discharges `S3V2Top.Leaves.timedWait_runOK2_el3`. -/
theorem timedWait_runOK2_el3_proved [hTW : IsaWitness.ModelIface.Step.S3TimedWait.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts] :
    S3V2F.timedWait_runOK2_el3 := by
  intro W hW hWd hWait sX u ha64 hI hT tw
  have hEd : EdscrPreserved12 := fun el rec ret off s t hel hCtx hQuiet hBrbe hTake =>
    hEl3.takeException_preserves_edscr el rec ret off s t
      (hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hCtx hQuiet hBrbe hTake
  have hE : ∀ t, ExecInvW W sX t → CallTaken W sX t := fun t ht =>
    Or.inr ⟨ht, ht.1.1.1.1.user.el0⟩
  have hDone12 : WfxEl12Done W sX (CallTaken W sX) := by
    intro v mid tE el rec hIv hKind hmr hmm hmt hel hEL hEl2 hRec hEdscr
    exact Or.inl (excTakenDone_of_receipt12 hW ha64 hIv rfl rfl hIv.1.1.2.2.2.2.2
      hmr hmm hmt hel hEL hEl2 (fun h => by rw [hKind] at h; cases h) hRec hEdscr)
  have hEl3Cb : WfxEl3Callback W sX (ExecW sX) (CallTaken W sX) := by
    intro before rec hIb hKind h3 hTwx hNoPa
    have hKindLive : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact Or.inl (by simp [EntryReportKind])
    have hNoFar : Exception.reportsFar rec.exceptype = false := by rw [hKind]; rfl
    have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
      rw [hKind]; rfl
    have hR := hT before (.takeException EL3 rec before.regs._PC 0) hIb
      (Or.inr ⟨rfl, Or.inl ⟨hKind, h3, hTwx⟩, Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)
    change RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_TakeException 3#2 rec before.regs._PC 0 before) at hR
    have hR' : RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
        (AArch64_TakeException 3#2 rec before.regs._PC 0 before) := by
      cases hRun : AArch64_TakeException 3#2 rec before.regs._PC 0 before with
      | ok a t => rw [hRun] at hR; exact hR
      | error e t =>
        rw [hRun] at hR
        cases e with
        | User u' =>
          obtain ⟨hA, hP⟩ := hR
          refine ⟨hA, ?_⟩
          by_cases hIs : IsExceptionTaken u' = true <;> simp only [hIs, ↓reduceIte] at hP ⊢
          · exact Or.inl hP
          · exact hP
        | _ => exact hR.elim
    exact stepOK_of_runOK2 hR'
  exact runOK2_of_stepOK (hTW.timedWait_el3_step hEd hWd hWait hI hE hDone12 hEl3Cb tw)

end IsaWitness.Cycle.Proof.S3V2.TimedWait
