/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFrame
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

export _root_.IsaWitness.Release.TwoRun (userPrefix_spair)
export _root_.IsaWitness.Release.TwoRun (userFetchAddr_spair)

open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp fetchAddrSet)

/-- The same mapped page can enter both primitive steps. -/
theorem prefixState : EdesrZero start.regs ∧ start.regs.PSTATE.nRW = 0#1 :=
  ⟨by decide +kernel, rfl⟩

theorem prefixInput : Arch.S3Fetch.Facts ∧ ModelFacts.Model.LocFrame.Alg.Facts ∧
    ∃ (_ : Event → Event) (S : SLab) (_ : SLab),
      (∀ s, S.sinv s → EdesrZero s.regs) ∧
      (∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false) ∧
      (∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r)) ∧
      ∀ s, S.sinv s → S.sinv (setReg pipeReg () s) := by
  let S : SLab := ⟨⟨[.field ._PC], fun _ => True, fun _ => True⟩, fun s => EdesrZero s.regs⟩
  refine ⟨inferInstance, inferInstance, id, S, S, fun _ h => h, ?_, fun _ h => h, ?_⟩
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  · exact fun _ h => h

theorem addressInput : Arch.S3Fetch.Facts ∧ ModelFacts.Model.LocFrame.Alg.Facts ∧
    ModelFacts.Model.Agree.Facts ∧ ∃ (_ : Event → Event) (S : SLab) (_ : SLab),
      (∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) ∧ Loc.field ._PC ∈ S.lab.pub ∧
      (∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false) ∧
      (∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r)) ∧
      ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs } := by
  let S : SLab := ⟨⟨[.field ._PC], fun _ => True, fun _ => True⟩,
    fun s => s.regs.PSTATE.nRW = 0#1⟩
  refine ⟨inferInstance, inferInstance, inferInstance, id, S, S, fun _ h => h,
    List.mem_singleton_self _, ?_, fun _ h => h, fun _ h => h⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact Or.inr (by decide)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
