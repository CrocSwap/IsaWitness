/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.Release.Export.UserSplitReady

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1.stepSupplier
set_option maxHeartbeats 1800000

export _root_.IsaWitness.Release.TwoRun (cyclePub_sub_P)
export _root_.IsaWitness.Release.TwoRun (agree_of_restoreAmb)
export _root_.IsaWitness.Release.TwoRun (agree_list_of_restoreAmb)
export _root_.IsaWitness.Release.TwoRun (quiet_pairM)

open Arch.ArchFacts.Exception.Internal.RestoreAlg (Facts)

theorem pcEnd : ∃ l, l ∈ cyclePubE := ⟨.field ._PC, by decide⟩

private theorem pcClean : ∀ l ∈ [Loc.field ._PC], ∀ w ∈ CycleAmbient, w.overlaps l = false := by
  decide

theorem restorePc : ModelFacts.Model.LocFrame.Alg.Facts ∧ Facts ∧ Step.StepFacts ∧
    ∃ r t : Regs, Footprint.restore CycleAmbient r t = r ∧
      ∃ l, ∀ w ∈ CycleAmbient, w.overlaps l = false := by
  have a : Facts := inferInstance
  exact ⟨inferInstance, a, inferInstance, start.regs, start.regs, a.restore_self _ _,
    .field ._PC, pcClean _ (List.mem_singleton_self _)⟩

theorem restoreList : ModelFacts.Model.LocFrame.Alg.Facts ∧ Facts ∧ Step.StepFacts ∧
    ∃ r t : Regs, Footprint.restore CycleAmbient r t = r ∧
      ∃ ls : List Loc, ∀ l ∈ ls, ∀ w ∈ CycleAmbient, w.overlaps l = false := by
  have a : Facts := inferInstance
  exact ⟨inferInstance, a, inferInstance, start.regs, start.regs, a.restore_self _ _,
    [.field ._PC], pcClean⟩

theorem quietUnit : ∃ _ : Event → Event, ModelFacts.Model.LocFrame.Alg.Facts ∧ Facts ∧
    Step.StepFacts ∧ ∃ (L : Lab) (x : SailM Unit),
      (∀ s, L.inv s.regs → Debug.Quiet x s ()) ∧
      (∀ l ∈ L.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
      (∀ r t, L.inv r → Footprint.restore CycleAmbient r t = r → L.inv t) ∧
      ∀ s s' t t', Low L s s' → x s = .ok () t → x s' = .ok () t' →
        t.choiceOcc = t'.choiceOcc := by
  have a : Facts := inferInstance
  refine ⟨id, inferInstance, a, inferInstance, ⟨[.field ._PC], fun _ => True, fun _ => True⟩,
    pure (), fun s _ => ⟨s, rfl, rfl, rfl, rfl, rfl, a.restore_self _ _⟩, pcClean,
    fun _ _ h _ => h, ?_⟩
  intro s s' t t' h ht ht'
  cases ht
  cases ht'
  exact h.occ

export _root_.IsaWitness.Release.TwoRun (cyclePubP_joint)

export _root_.IsaWitness.Release.TwoRun (profOffInv_of_off)

/-- A single non-reset EL0 state with branch recording and profiling disabled. -/
theorem profileInput : Step.StepFacts ∧ ∃ _ : ModelFacts.ForArch,
    ModelFacts.Model.LocFrame.Alg.Facts ∧ Facts ∧ ∃ s : State,
      Debug.Off s ∧ Arch.BranchProfOff.BrbeOffR s.regs ∧
        IsaWitness.Forms.TwoRun.ProfInv s.regs := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, start,
    IsaWitness.Release.Instruction.Lanes.Split.debug_off, ?_, ?_⟩
  · unfold Arch.BranchProfOff.BrbeOffR Regime.haveEL
    decide +kernel
  · unfold IsaWitness.Forms.TwoRun.ProfInv
    decide +kernel

end IsaWitness.Release.Export.InstructionFacts.TwoRun
