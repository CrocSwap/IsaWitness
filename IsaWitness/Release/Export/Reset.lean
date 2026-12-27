/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.ModelIface.Step.Export.UserResetFetch

public noncomputable section
open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.Proof.Entry (RunStatePremises)
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Proof.Entry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Translate IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry
namespace IsaWitness.Release.Export.Reset
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Reset preserves both executable mappings and fault outcomes. -/
theorem fetchTranslationOutcome_reset {s : State} {pc : BitVec 64} {c : Cfg}
    {acc : AccessDescriptor} (h : FetchTranslationOutcome s pc c acc) :
    FetchTranslationOutcome (resetSeeState s) pc c acc := by
  cases h with
  | mapped scope mem ok =>
    exact .mapped (SeeScope.inScope_See seeResetValue scope)
      (SeeScope.memPremises_See seeResetValue mem) ok
  | fault k l scope mem fault =>
    exact .fault k l (SeeScope.inScope_See seeResetValue scope)
      (SeeScope.memPremises_See seeResetValue mem) fault

/-- D306: every input describes the pre-reset state. -/
theorem runPremises_reset (s : State) (c : Cfg) (acc : AccessDescriptor)
    (st : RunStatePremises s) (ha : ifetchAcc s = some acc)
    (ht : FetchTranslationOutcome s s.regs._PC c acc)
    (hr : (translate c (memOf s) (accessOf acc true) s.regs._PC).residuals = []) :
    RunPremises (resetSeeState s) c acc :=
  runPremises_of_state_reset s c acc st ha (SeeScope.ifetchAcc_See s seeResetValue)
    (fetchTranslationOutcome_reset ht) hr

/-- Reset changes neither projected registers nor any of the vector file or EL0 byte view. -/
theorem resetProjection (s : State) :
    projRegs (resetSeeState s) = projRegs s ∧ (resetSeeState s).regs._Z = s.regs._Z ∧
    ∀ q, el0ReadByte? (resetSeeState s) q = el0ReadByte? s q := by
  refine ⟨resetSeeState_projRegs s, rfl, fun q => ?_⟩
  have cfg : cfgAt (resetSeeState s) q = cfgAt s q := SeeScope.cfgAt_See s seeResetValue q
  unfold el0ReadByte?
  rw [cfg]
  rfl

theorem flatRead_reset (s : State) (f : BitVec 64 → BitVec 8) (q : BitVec 64) :
    (∀ b, el0ReadByte? (resetSeeState s) q = some b → f q = b) ↔
    (∀ b, el0ReadByte? s q = some b → f q = b) := by
  rw [(resetProjection s).2.2 q]

end IsaWitness.Release.Export.Reset
