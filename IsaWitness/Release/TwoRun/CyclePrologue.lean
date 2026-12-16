/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle

/-!
# `Release.TwoRun.CyclePrologue`: pairing the cycle prologue (C6 piece 1, D1678)

The cycle under `Debug.Off` is `cycleDraws; TakePendingInterrupts req; resetCheck; userBody`: the
split of `__TopLevel` is `Cycle.Proof.S3V2.Top.topLevel_of_body` (no interrupt taken) and
`UserView.topLevel_userBody` (ModelIface `CycleUsable`), whose first step is the `cycleDraws` paired
here.
This module pairs the prologue, one step at a time, on the state-invariant layer (`SLab`):
* `cycleDraws_spair`: from every `SLow S` pair both runs draw the same request (`Eq`), emit
  nothing and keep their states, so they end `SLow S`. It uses only the public choice state
  (`Low.choice`, claim condition `CC-TR-UNKNOWN`), through the single-run `cycleDraws_run`.
* `resetCheck_spair`: when the state invariant gives `BttNotReset` (as `StepReady` does), both runs
  return `()`, emit nothing and keep their states (single run: `resetCheck_run`).
* `takePending_spair_instr` (Doug D1698): the interrupt poll, paired only for cycles whose outcome
  is `.instr` in BOTH runs, i.e. both polls returned `false`. No branch is paired: an
  interrupt-taking cycle is a kernel event in the run decomposition (OSWitness `AsyncEvent`), not a
  program step. Claim condition `CC-TR-IRQPUBLIC` (D1698): the interrupt schedule (at which program
  step an interrupt is taken) is the same in both runs, chosen by the environment independently of
  the secret. The kernel handler is outside the claim (the OS contract preserves the program
  view). The consumer is the Phase C CT join (paired runs with the same interrupt points decompose
  into paired program steps and identical kernel events), not built here. OPEN premise
  `TpiChoicePair`: the two polls leave equal choice state and occurrence counters (the poll draws
  at occurrence labels on a register-dependent path).
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle (resetCheck)
open IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run resetCheck_run
  takePending_false_same)
set_option autoImplicit false

/-- `cycleDraws` pairs with itself from every `SLow S` pair: equal requests, no events, `SLow S`
kept. -/
theorem cycleDraws_spair [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {er : Event → Event} {S Se : SLab} :
    SPairM er S Se S Eq cycleDraws cycleDraws := by
  intro s s' h
  unfold SPairAt
  rw [cycleDraws_run s, cycleDraws_run s']
  exact ⟨by rw [h.1.choice], ⟨[], [], by simp, by simp, rfl⟩, h⟩

/-- `resetCheck` pairs with itself when `S.sinv` gives `BttNotReset`: no events, `SLow S` kept. -/
theorem resetCheck_spair {er : Event → Event} {S Se : SLab}
    (hbtt : ∀ s, S.sinv s → BttNotReset s.regs) :
    SPairM er S Se S Eq resetCheck resetCheck := by
  intro s s' h
  unfold SPairAt
  rw [resetCheck_run s (hbtt s h.2.1), resetCheck_run s' (hbtt s' h.2.2)]
  exact ⟨rfl, ⟨[], [], by simp, by simp, rfl⟩, h⟩

/-- OPEN premise: two `S`-low polls that both return `false` leave equal choice state and
occurrence counters, and keep the state invariant. -/
@[expose] def TpiChoicePair (S : SLab) (req : InterruptReq) : Prop :=
  ∀ s s' t t' : State, SLow S s s' → TakePendingInterrupts req s = .ok false t →
    TakePendingInterrupts req s' = .ok false t' →
    t.choiceState = t'.choiceState ∧ t.choiceOcc = t'.choiceOcc ∧ S.sinv t ∧ S.sinv t'

/-- The interrupt poll on `.instr` cycles (D1698): when both runs' polls return `false`, they
return the same value, emit nothing, and end `SLow S`. -/
theorem takePending_spair_instr [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    {er : Event → Event} {S Se : SLab} {req : InterruptReq}
    (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hchoice : TpiChoicePair S req) {s s' t t' : State} (h : SLow S s s')
    (ht : TakePendingInterrupts req s = .ok false t)
    (ht' : TakePendingInterrupts req s' = .ok false t') :
    SPairAt er Se S Eq (TakePendingInterrupts req) (TakePendingInterrupts req) s s' := by
  have e := takePending_false_same req (huser s h.2.1) (htme s h.2.1) ht
  have e' := takePending_false_same req (huser s' h.2.2) (htme s' h.2.2) ht'
  obtain ⟨hc, ho, hi, hi'⟩ := hchoice s s' t t' h ht ht'
  unfold SPairAt
  rw [ht, ht']
  refine ⟨rfl, ⟨[], [], by simp [e.2.2.2], by simp [e'.2.2.2], rfl⟩, ⟨?_, hi, hi'⟩⟩
  obtain ⟨hl, _⟩ := h
  exact { regs := by rw [e.1, e'.1]; exact hl.regs
          choice := hc
          occ := ho
          mem := by rw [e.2.1, e'.2.1]; exact hl.mem
          inv := by rw [e.1]; exact hl.inv
          inv' := by rw [e'.1]; exact hl.inv' }

end IsaWitness.Release.TwoRun
