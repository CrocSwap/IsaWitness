/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Program
public import IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.AlwaysErr

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option pp.maxSteps 9000
set_option linter.unusedSimpArgs false

/-! Shared step for the `Modes` case modules (split for the 60 s budget). -/

theorem Internal.el2ModeValue (bits : BitVec 2) (s : State) (mode : s.regs.PSTATE.EL = 0#2) :
    (if BitVec.extractLsb 0 0 bits = 0#1 then .ok true s else
      (match bits with
        | 1#2 => EStateM.bind (readReg Register.PSTATE) fun p =>
            EStateM.bind (pure (p.EL == 0#2)) fun enabled =>
              if enabled then EStateM.bind (readReg Register.HCR_EL2) fun hcr =>
                pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
              else pure false
        | _ => (pure false : SailM Bool)) s) =
    .ok ((BitVec.extractLsb 0 0 bits == 0#1) ||
      (bits == 1#2 && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1)) s := by
  rcases bit2_cases bits with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [mode, EStateM.bind, PreSail.readReg_apply, pure_apply,
      Sail.BitVec.extractLsb]

end IsaWitness.Std.SveAccess
end
