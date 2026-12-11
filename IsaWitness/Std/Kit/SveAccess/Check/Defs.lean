/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.AlwaysErr
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

abbrev OriginalAccessEq :=
  ∀ (next : Prog) (s : State), ReadyBtiStep.ExecutionConfig s.regs →
    featureAt s.regs .FEAT_SVE = true →
    (CheckOriginalSVEEnabled () >>= fun _ => next.run) s = (checkVectorMode false next).run s

abbrev StreamingAccessEq :=
  ∀ (next : Prog) (s : State), ReadyBtiStep.ExecutionConfig s.regs →
    (CheckSMEEnabled () >>= fun _ => next.run) s = (checkVectorMode true next).run s

private def streamingGate (trap : BitVec 2 → SailM Unit) : SailM Unit := do
  let p ← readReg Register.PSTATE
  if p.SM == 0#1 then
    let p ← readReg Register.PSTATE
    trap p.EL
  else pure ()

end IsaWitness.Std.SveAccess
end
