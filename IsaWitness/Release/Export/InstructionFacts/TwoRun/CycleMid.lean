/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid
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

import IsaWitness.ModelIface.Step.Export.ChoiceAgreeOff
import IsaWitness.ModelIface.Step.Export.DebugOffAgree
import IsaWitness.ModelIface.Arch.Export.QuietEdscr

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

open IsaWitness.ModelIface.Step.DebugOffAgree
open IsaWitness.Std.UserView.SpeQuery (speReads)
export _root_.IsaWitness.Release.TwoRun (userMid_spair)

private theorem midDebug (s : State) (c : BitVec 4) (w : BitVec 32) (h : Debug.Off s) :
    Debug.Off (midState w s c) := by
  have A : ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hd : ∀ l ∈ debugOffLocs, ∀ v ∈ midRestFp, v.overlaps l = false := by decide
  have hc : ∀ l ∈ debugOffLocs, ∀ v ∈ condFp, v.overlaps l = false := by decide
  refine debugOff_of_agree h rfl rfl rfl ?_ rfl rfl rfl
  intro l hl
  exact A.agree_trans (A.agree_of_frames (midRest_frames w) (hd l hl) s.regs)
    (A.agree_of_frames (cond_frames c) (hc l hl) _) l (List.mem_singleton_self _)

private theorem speStable (s t : State) (h : Debug.Off s)
    (ht : (SPEPreExecution () : SailM Unit) s = .ok () t) :
    t.regs = s.regs ∧ Debug.Off t := by
  obtain ⟨hr, hm, htags, hev⟩ := Arch.QuietEdscr.spePre_frame h ht
  refine ⟨hr, debugOff_of_agree h hm htags hev ?_ ?_ ?_ ?_⟩
  · rw [hr]
    exact fun l _ => LocAlg.copy_self l _
  all_goals rw [hr]

private theorem userTransfer {s t : State} (h : Debug.UserCtx s) (e : t.regs = s.regs) :
    Debug.UserCtx t :=
  ⟨e ▸ h.el0, e ▸ h.aarch64, e ▸ h.noAArch32Above, e ▸ h.securityEncoding,
    e ▸ h.aa64el0, e ▸ h.pmuCounters⟩

theorem midInput : Exists fun [ModelFacts.ForArch] =>
    Arch.ArchFacts.Translate.Internal.Run.Facts ∧
    Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
    Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts ∧
    Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧ ModelFacts.Model.LocFrame.Alg.Facts ∧
    ∃ (_ : Event → Event) (S : SLab) (_ : SLab) (w : BitVec 32),
    (∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none) ∧
    (∀ s, S.sinv s → Debug.Off s) ∧
    (∀ s, S.sinv s → Debug.UserCtx s) ∧
    (∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r') ∧
    (QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC)) ∧
    (QuietChoicePair S (SPEPreExecution ())) ∧
    (∀ l ∈ S.lab.pub, ∀ v ∈ condFp, v.overlaps l = false) ∧
    (∀ l ∈ S.lab.pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false) ∧
    (∀ r, S.lab.inv r → S.lab.inv (midRest w r)) ∧
    (∀ r c, S.lab.inv r → S.lab.inv (condSet c r)) ∧
    (∀ (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c)) := by
  let S : SLab := ⟨⟨Loc.field ._PC :: speReads, fun _ => True, fun _ => True⟩,
    fun s => Debug.Off s ∧ Debug.UserCtx s ∧ PmuOff s.regs ∧
      Register.__emulator_termination_opcode.get s.regs = none⟩
  have occupied : S.sinv st :=
    ⟨off, user, by unfold PmuOff; decide +kernel, by decide +kernel⟩
  have kept (s t : State) (h : S.sinv s)
      (ht : (SPEPreExecution () : SailM Unit) s = .ok () t) : S.sinv t := by
    obtain ⟨hr, ho⟩ := speStable s t h.1 ht
    exact ⟨ho, userTransfer h.2.1 hr, hr ▸ h.2.2⟩
  have hs : QuietChoicePair S (SPEPreExecution ()) := by
    intro s r t u a b h ht hu
    cases a
    cases b
    have ha : Agree speReads s.regs r.regs :=
      fun l hl => h.1.regs l (List.mem_cons_of_mem _ hl)
    exact ⟨(Step.ChoiceAgreeOff.spePre_choice_agreeOff h.2.1.1 h.2.2.1 ha
      h.1.choice h.1.occ ht hu).2, kept _ _ h.2.1 ht, kept _ _ h.2.2 hu⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, id, S, S, 0, fun _ h => h.2.2.2, fun _ h => h.1,
    fun _ h => h.2.1, ?_, fun _ _ _ _ => trivial,
    pmuEvent_quietChoicePair (S := S) (fun _ h => h.2.2.1) _, hs, ?_, ?_,
    fun _ _ => trivial, fun _ _ _ => trivial, ?_⟩
  · dsimp only [S]; decide
  · dsimp only [S]; decide
  · dsimp only [S]; decide
  intro s c h
  have u := h.2.1
  exact ⟨midDebug s c _ h.1, ⟨u.el0, u.aarch64, u.noAArch32Above, u.securityEncoding,
    u.aa64el0, u.pmuCounters⟩, h.2.2.1, h.2.2.2⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
