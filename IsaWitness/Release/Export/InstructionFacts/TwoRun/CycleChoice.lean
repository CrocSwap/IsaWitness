/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleChoice
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
import IsaWitness.Release.Instruction.Atomic.Synthetic.Poll
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.TwoRun (pollLocs cycleReq cycleDraws_run)
open IsaWitness.Release.Instruction.Atomic.Synthetic (user st pollSkip)
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (tpiChoicePair_discharged takePending_spair_instr)

private theorem pollUser (s : State) (h : mappedLabel.sinv s) : Debug.UserCtx s :=
  ⟨h.1 ▸ user.el0, h.1 ▸ user.aarch64, h.1 ▸ user.noAArch32Above,
    h.1 ▸ user.securityEncoding, h.1 ▸ user.aa64el0, h.1 ▸ user.pmuCounters⟩

private theorem pollTme (s : State) (h : mappedLabel.sinv s) :
    featureAt s.regs .FEAT_TME = false := by
  rw [h.1]
  decide +kernel

private theorem pollPublic (s t : State) (h : SLow mappedLabel s t) :
    Agree pollLocs s.regs t.regs := by
  rw [h.2.1.1, h.2.2.1]
  exact fun l _ => LocAlg.copy_self l _

private theorem pollKept (s t : State) (h : mappedLabel.sinv s)
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) : mappedLabel.sinv t :=
  ⟨hr.trans h.1, hm.trans h.2⟩

theorem pollInput : Exists fun [ModelFacts.ForArch] =>
    Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts ∧
    ∃ (S : SLab) (_ : InterruptReq), (∀ s, S.sinv s → Debug.UserCtx s) ∧
      (∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false) ∧
      (∀ s t, SLow S s t → Agree pollLocs s.regs t.regs) ∧
      ∀ s t : State, S.sinv s → t.regs = s.regs → t.mem = s.mem → S.sinv t :=
  ⟨inferInstance, inferInstance, mappedLabel, cycleReq st.choiceState,
    pollUser, pollTme, pollPublic, pollKept⟩

theorem pendingInput : Exists fun [ModelFacts.ForArch] =>
    Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts ∧
    ∃ (_ : Event → Event) (S : SLab) (_ : SLab) (req : InterruptReq),
      (∀ s, S.sinv s → Debug.UserCtx s) ∧
      (∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false) ∧ TpiChoicePair S req ∧
      ∃ s s' t t' : State, SLow S s s' ∧ TakePendingInterrupts req s = .ok false t ∧
        TakePendingInterrupts req s' = .ok false t' := by
  obtain ⟨req, u, v, hd, ht⟩ := pollSkip
  rw [cycleDraws_run] at hd
  cases hd
  exact ⟨inferInstance, inferInstance, id, mappedLabel, mappedLabel, _, pollUser, pollTme,
    tpiChoicePair_discharged pollUser pollTme pollPublic pollKept,
    st, st, v, v, labelOccupied, ht, ht⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
