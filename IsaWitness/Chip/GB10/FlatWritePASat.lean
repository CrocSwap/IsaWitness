/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.FlatV1Sat
public import IsaWitness.Std.UserView.Leak.FlatWritePA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs

/-!
# GB10 non-vacuity of `el0WritePA_of_ready` (A48 option (b))

At the GB10 mapped store state of `FlatV1Sat` (`gb10_writeReady`), every byte of the 8-byte store at VA 0 has a
successful EL0 write translation. Negative control: a kernel-half VA (E0PD1) has none.
-/

namespace IsaWitness.Chip.GB10.FlatWritePASat
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Chip.GB10.TranslateScope IsaWitness.Chip.GB10.StoreWitness
open IsaWitness.Chip.GB10.FlatV1Sat
set_option autoImplicit false

public section

/-- The 8 written bytes of the GB10 witness store are EL0-write-translatable. -/
theorem gb10_el0WritePA : ∀ i < 8, (Leak.el0WritePA? mappedState (0#64 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨_, _, -, -, -, -, -, -, hplan, -⟩ := gb10_writeReady
  exact Leak.el0WritePA_of_writePlan hplan

set_option maxHeartbeats 4000000 in
/-- Negative control: a kernel-half VA has no EL0 write translation. -/
theorem el0WritePA_kernelHalf_control :
    (Leak.el0WritePA? mappedState 0xFFFF000000000000#64).isSome = false := by
  decide +kernel

end

end IsaWitness.Chip.GB10.FlatWritePASat
