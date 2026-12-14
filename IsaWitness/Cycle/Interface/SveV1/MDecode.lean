/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open Cycle UserView IsaWitness.Chip IsaWitness.Chip.GB10 Regime SimdAccess
set_option autoImplicit false

structure DecoderStart (s x : State) (w : BitVec 32) : Prop where
  fetch : ∃ c acc, FetchHyp s c acc
  matched : MatchesChipFull gb10 s.regs
  key : ∃ k : DeltaKey, w &&& k.desc.mask = k.desc.value
  reach : ∃ f drawn, ReachExec s f x drawn w

/-- Internal obligations at the decoder boundary. Each outcome requires its own
post-state controls. No trace equality is assumed. -/
structure DecodeEndFacts : Prop where
  retired : ∀ (real : Type) [SailReal real] {s x z w}, DecoderStart s x w →
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z → CycleExecReady z
  taken : ∀ (real : Type) [SailReal real] {s x z w ex}, DecoderStart s x w →
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z →
    IsExceptionTaken ex = true →
    Register.SPESampleInFlight.get z.regs = false ∧
    (Register.ShouldAdvanceSS.get z.regs = true →
      featureAt z.regs .FEAT_RME = false ∧ haveEL z.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get z.regs) = 1#1 ∧
      noAArch32Above z.regs ∧ featureAt z.regs .FEAT_AA64EL0 = true ∧
      (z.regs.PSTATE.EL = EL2 → el2At z.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get z.regs) = 0#1)
  undefinedEntry : ∀ (real : Type) [SailReal real] {s x z w}, DecoderStart s x w →
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z →
    CycleExecReady z ∧ CycleSynchronousEntryConfig z.regs
  eventPrefix : ∀ (real : Type) [SailReal real] {s x w}, DecoderStart s x w →
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    ∃ δ, z.events.toList = x.events.toList ++ δ

end IsaWitness.Std.SveV1
