/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Std.Base.Decode.Binding.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 14000

/-- Transfer the outcome of a BTI-indexed SVE body across the SEE update,
decode binding and A64 decode-execute wrapper. -/
theorem gb10_sve_decode_outcome {real : Type} [SailReal real]
    {model : String} {k : RegistryV2.Key model} (d : RegistryV2.Descriptor k)
    (word : BitVec 32) (s : State) (ready : RegistryV2.Ready d s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {decoder : SailM Unit} {body : Bool → Prog}
    (binding : IsaWitness.Std.Decode.Binding word d.seeIndex decoder)
    (decode : ∀ t : State, ∀ bti, ReadyBtiStep.ExecutionConfig t.regs →
      featureAt t.regs .FEAT_BTI = bti → decoder t = (body bti).run t)
    (execute : ∀ bti, ∀ t : State, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → DecoderOutcome (body bti).run t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 word) s := by
  let t := {s with regs := Register.SEE.set d.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have phaseT : CycleExecReady t := cycleExecReady_see s d.seeIndex phase
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have dispatch := binding.dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)
  exact gb10_v2_decode_outcome word s phase (dispatch.trans (decode t _ cfg rfl))
    (execute _ t cfg phaseT enc matched)

end IsaWitness.Chip.GB10
end
