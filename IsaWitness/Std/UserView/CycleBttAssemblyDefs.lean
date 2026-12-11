/- BttPreserved assembly: the user body keeps Branchtypetaken ≠ RESET. Proved pieces are the B1 frames
(CycleBtt); the parts owned elsewhere enter as named hypotheses:
  hFetch   : __FetchInstr fault path (exception entry, OPEN (a))
  hDec     : the form decode-execute (B2 bttKept from the hw-1 generator + 14 branch value lemmas via hint_branch_ne)
  hHandler : execHandler (exception entry, OPEN (a))
  hEnd     : userEnd at the post-decode state (userEnd_keeps + Debug.Off preserved, hw-1 offKept, OPEN (b)). -/
module
public import IsaWitness.Std.UserView.Cycle.Defs.CycleBtt
public import IsaWitness.Std.UserView.Cycle.Internal.CycleUsable

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
noncomputable section
variable {real : Type} [SailReal real]

/-- x run from t ends (ok or error) with Branchtypetaken ≠ RESET whenever it starts that way. -/
def KeepsBtt {α : Type} (x : SailM α) (t : State) : Prop :=
  BttNotReset t.regs → BttNotReset (stateOf (x t)).regs

end
end IsaWitness.Std.UserView
