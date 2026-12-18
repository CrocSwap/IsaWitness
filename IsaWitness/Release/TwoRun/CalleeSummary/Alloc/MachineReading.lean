/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineView
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ChosenView

public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std.Translate IsaWitness.Release.Export.CalleeSummary.Alloc
set_option autoImplicit false
variable {tg : Bool}
set_option maxRecDepth 20000

theorem loadView (r : BitVec 64 × Nat) (hr : r ∈ Example.e.loads) :
    ViewHolds (el0ReadByte? (stateFor tg)) Example.M r.1 r.2 :=
  fun j hj => (data r (List.mem_append_left _ hr) j hj).2.1

theorem readingView : ReadingView (el0ReadByte? (stateFor tg)) Example.M (tpidr (stateFor tg)) := by
  rw [show tpidr (stateFor tg) = Example.TLS from tls]
  refine ⟨?_,?_,?_,?_,fun _ => ?_⟩
  · exact loadView (Example.TLS + 32#64,16) (by decide +kernel)
  · exact loadView (Example.SLOT,8) (by decide +kernel)
  · exact loadView (Example.PG + 8#64,8) (by decide +kernel)
  · exact loadView (Example.PG + 16#64,4) (by decide +kernel)
  · exact loadView (Example.B1,8) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
