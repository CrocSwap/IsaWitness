/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Outcome.OutcomeDefs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome

public section
namespace IsaWitness.ModelIface.Step.SveV1
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem decodeNoRetry {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (phase : CycleExecReady s)
    (safe : ∀ e t, (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s =
      .error (.User e) t → e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s := by
  apply decodeExecute_eq_of_noSee w s phase.1.off
  cases eq : (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s with
  | ok => trivial
  | error e t =>
    cases e with
    | User e => rcases safe e t eq with rfl | rfl <;> rfl
    | _ => trivial

end IsaWitness.ModelIface.Step.SveV1
