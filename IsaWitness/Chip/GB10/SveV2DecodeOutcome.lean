/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Ready
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
set_option autoImplicit false

theorem gb10_v2_decode_outcome {real : Type} [SailReal real] (word : BitVec 32)
    (s : State) (phase : CycleExecReady s) {t : State} {p : SailM Unit}
    (eq : (__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s = p t)
    (out : DecoderOutcome p t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 word) s := by
  have off := ((cycleExecReady_iff _).1 phase).1.off
  have noSee : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s) := by
    rw [eq]
    exact out.2.1
  exact decoderOutcome_of_eq ((decodeExecute_eq_of_noSee word s off noSee).trans eq) out

theorem v2_see_config {model : String} {k : RegistryV2.Key model} {d : RegistryV2.Descriptor k}
    {s : State} (ready : RegistryV2.Ready d s) (see : Int) :
    ReadyBtiStep.ExecutionConfig (Register.SEE.set see s.regs) := by
  refine ⟨ready.el0,ready.aarch64,ready.aa64el0,ready.noAArch32Above,?_⟩
  have impl := ready.implementationParameters
  unfold ImplementationParametersWellFormed at impl ⊢
  exact impl

end IsaWitness.Chip.GB10
end
