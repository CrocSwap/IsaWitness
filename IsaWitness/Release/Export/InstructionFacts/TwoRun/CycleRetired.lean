/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleRetired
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

public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
import IsaWitness.Release.TwoRun.NoPerfPmu
import IsaWitness.Release.TwoRun.CyclePubEnd

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st off user)
open ArmFull.Functions IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1.stepSupplier
set_option maxHeartbeats 1800000

export _root_.IsaWitness.Release.TwoRun (retired_spair)

theorem retireInput : Exists fun [ModelFacts.ForArch] =>
    Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
    Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    ModelFacts.Model.LocFrame.Alg.Facts ∧
    ∃ (_ : Event → Event) (S : SLab) (_ : SLab),
    (∀ s, S.sinv s → Debug.Off s) ∧
    (∀ s, S.sinv s → Debug.UserCtx s) ∧
    (∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r') ∧
    (QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED)) := by
  obtain ⟨_, _, ha, _⟩ := cyclePubE_joint
  let S : SLab := ⟨⟨cyclePubE, fun _ => True, fun _ => True⟩, fun s => s = st⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, id, S, S,
    fun _ h => h ▸ off, fun _ h => h ▸ user, ha, fun _ _ _ _ => trivial,
    pmuEvent_quietChoicePair ?_ _⟩
  intro s h
  change s = st at h
  subst s
  unfold PmuOff
  decide +kernel

end IsaWitness.Release.Export.InstructionFacts.TwoRun
