/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Frame.Internal.BttCycle

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Btt
set_option autoImplicit false

/-- A decoder that keeps Branchtypetaken away from RESET retains that
property through retirement, exception handling and the user epilogue. -/
theorem sve_suffix_btt {real : Type} [SailReal real] {w : BitVec 32} {s : State}
    (drawn : __InstrEnc × BitVec 32)
    (kept : KeepsBtt (__DecodeExecute (real := real) .__A64 w) s) :
    KeepsBtt (do
      sailTryCatch (do
          __DecodeExecute (real := real) .__A64 w
          PMUEvent PMU_EVENT_INST_RETIRED)
        (execHandler drawn.1 drawn.2)
      userEnd) s := by
  refine keeps_bindI (keeps_tryCatchI (keeps_bindI kept ?_) ?_) ?_
  · exact fun _ t _ => toKeeps (pmuK _) t
  · exact fun ex t => toKeeps (execHandlerK _ _ ex) t
  · exact fun _ t _ => toKeeps userEndK t

end IsaWitness.Chip.GB10
end
