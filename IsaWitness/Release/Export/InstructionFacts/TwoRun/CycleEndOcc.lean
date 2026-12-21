/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
public import IsaWitness.Release.TwoRun.CycleEndOcc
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
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
  (cycleEpilogueReady_iff)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st off user)
open ArmFull.Functions IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1.stepSupplier
set_option maxHeartbeats 1800000

export _root_.IsaWitness.Release.TwoRun (userEnd_spair_discharged)

private theorem keepsSample (r : Regs) : Register.SPESampleInFlight.get (endCoreFn r) =
    Register.SPESampleInFlight.get r := by
  have h := congrArg Register.SPESampleInFlight.get (endCore_frames r)
  simp only [Footprint.restore, endFp, List.foldl_cons, List.foldl_nil, Loc.copy,
    PField.set, Register.SPESampleInFlight, Regs.ref_Bool, RegMap.set] at h
  exact h

private theorem keepsSS (r : Regs) : (endCoreFn r).ShouldAdvanceSS = r.ShouldAdvanceSS := by
  have h := congrArg Regs.ShouldAdvanceSS (endCore_frames r)
  simp only [Footprint.restore, endFp, List.foldl_cons, List.foldl_nil, Loc.copy,
    PField.set] at h
  exact h

private theorem endReady (s : State) (h : Register.SPESampleInFlight.get s.regs = false ∧
    s.regs.ShouldAdvanceSS = false) : StepInt.CycleEpilogueReady s :=
  (cycleEpilogueReady_iff s).2 ⟨h.1, fun hh => False.elim (Bool.false_ne_true (h.2.symm.trans hh))⟩

private theorem endKept (s t : State) (h : Register.SPESampleInFlight.get s.regs = false ∧
    s.regs.ShouldAdvanceSS = false) (hr : t.regs = endCoreFn s.regs) :
    Register.SPESampleInFlight.get t.regs = false ∧ t.regs.ShouldAdvanceSS = false :=
  ⟨(congrArg Register.SPESampleInFlight.get hr).trans ((keepsSample s.regs).trans h.1),
    (congrArg Regs.ShouldAdvanceSS hr).trans ((keepsSS s.regs).trans h.2)⟩

theorem endInput : Exists fun [ModelFacts.ForArch] =>
    Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts ∧
    ModelFacts.Model.LocFrame.Alg.Facts ∧
    ∃ (_ : Event → Event) (S : SLab) (_ : SLab),
    (∀ s, S.sinv s → StepInt.CycleEpilogueReady s) ∧
    (∀ l ∈ endReads, l ∈ S.lab.pub) ∧
    (∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false) ∧
    (∀ r, S.lab.inv r → S.lab.inv (endCoreFn r)) ∧
    (∀ l ∈ ssReads, l ∈ S.lab.pub) ∧
    (Loc.field .ShouldAdvanceSS ∈ S.lab.pub) ∧
    (∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) := by
  obtain ⟨_, _, _, _, _, _, fp, reads, ss, adv, _⟩ := cyclePubE_joint
  let S : SLab := ⟨⟨cyclePubE, fun _ => True, fun _ => True⟩,
    fun s => Register.SPESampleInFlight.get s.regs = false ∧ s.regs.ShouldAdvanceSS = false⟩
  have hst : S.sinv st := by
    change Register.SPESampleInFlight.get st.regs = false ∧ st.regs.ShouldAdvanceSS = false
    decide +kernel
  exact ⟨inferInstance, inferInstance, inferInstance, id, S, S, endReady,
    reads, fp, fun _ _ => trivial, ss, adv, fun s t h hr _ => endKept s t h hr⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
