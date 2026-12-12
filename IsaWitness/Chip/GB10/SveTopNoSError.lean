/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReachTop
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Chip.GB10.SveReachBody
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleUsable

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
public section
variable {real : Type} [SailReal real] {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}


/-- The top handler cannot introduce an SError unless the reached body
already raised one. -/
theorem sve_top_noSError (reach : ReachExec s sF sX drawn w) (off : Debug.Off s)
    (safe : AvoidsSErrorAt (sve_decoded_body (real := real) drawn w) sX) :
    AvoidsSErrorAt (__TopLevel (real := real) ()) s := by
  have post : AvoidsSErrorAt (sailTryCatch (sve_decoded_body (real := real) drawn w) topHandler) sX := by
    apply avoidsSErrorCatchAt
    intro ex t ran
    cases ex with
    | Error_SError b => exact False.elim (safe b t ran)
    | Error_ExceptionTaken u => exact avoidsSErrorPureAt () t
    | _ => intro b u h; cases h
  intro b t
  rw [sve_reach_top_eq reach off]
  exact post b t

end
end IsaWitness.Chip.GB10
