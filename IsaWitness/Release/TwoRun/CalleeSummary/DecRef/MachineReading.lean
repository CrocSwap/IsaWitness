/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineView
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ChosenView
/-! `(stateFor tg)`'s EL0 view gives the reading its machine image's bytes (C3 N-W1).
Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10). -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std.Translate IsaWitness.Release.Export.CalleeSummary.DecRef
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (ViewHolds)
set_option autoImplicit false
variable {tg : Bool}
set_option maxRecDepth 20000

theorem loadView (r : BitVec 64 × Nat) (hr : r ∈ Example.e.loads) :
    ViewHolds (el0ReadByte? (stateFor tg)) Example.M r.1 r.2 :=
  fun j hj => (data r (List.mem_append_left _ hr) j hj).2.1

theorem readingView : ReadingView (el0ReadByte? (stateFor tg)) Example.M (Example.B + mapSlot) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact loadView (object Example.M, 4) (by decide +kernel)
  · exact loadView (object Example.M + 4#64, 4) (by decide +kernel)
  · exact loadView (Example.B + mapSlot, 8) (by decide +kernel)
  · exact loadView (segmentSlot Example.M (Example.B + mapSlot), 8) (by decide +kernel)
  · exact loadView (pageSlot Example.M (Example.B + mapSlot), 8) (by decide +kernel)
  · exact loadView (selectedPage Example.M (Example.B + mapSlot), 8) (by decide +kernel)
  · exact loadView (selectedPage Example.M (Example.B + mapSlot) + 24#64, 8) (by decide +kernel)
  · exact loadView (selectedPage Example.M (Example.B + mapSlot) + 16#64, 4) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
