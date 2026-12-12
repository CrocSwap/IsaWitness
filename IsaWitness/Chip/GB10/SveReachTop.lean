/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem sve_reach_top_eq (reach : ReachExec s sF sX drawn w) (off : Debug.Off s) :
    (__TopLevel (real := real) () : SailM Unit) s =
      sailTryCatch (sve_decoded_body (real := real) drawn w) topHandler sX := by
  obtain ⟨req,s0,s1,s2,draws,pending,reset,body⟩ := sve_reach_body (real := real) reach
  rw [topLevel_eq real s off]
  simp only [bind,EStateM.bind,draws,interruptCatch,sailTryCatch,PreSail.sailTryCatch,
    EStateM.tryCatch,pending,Bool.not_false,ite_true,reset,body]

theorem sve_reach_top (reach : ReachExec s sF sX drawn w) (off : Debug.Off s)
    (clean : NoME (sve_decoded_body (real := real) drawn w) sX)
    (safe : AvoidsSErrorAt (sve_decoded_body (real := real) drawn w) sX) :
    NoME (__TopLevel (real := real) ()) s := by
  have good := noME_tryCatch (h := topHandler) clean (fun ex t err =>
    topHandler_noME ex t (fun b eq => safe b t (eq ▸ err)))
  unfold NoME
  rw [sve_reach_top_eq reach off]
  exact good

end
end IsaWitness.Chip.GB10
