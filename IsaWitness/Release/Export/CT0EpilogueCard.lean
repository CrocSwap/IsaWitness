/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Witness

/-!
# `IsaWitness.Release.Export.CT0EpilogueCard`: epilogue readiness at a user state (D2122 T6 (2c))

`epilogueReady_of_off`: with `Debug.Off` (sample idle, software step off), `Debug.UserCtx`
(EL0, AArch64 below and above) and the chip's `NonSecureCycle` (RME off, EL3 present, `SCR_EL3.NS`
set), the cycle epilogue is ready (`StepInt.CycleEpilogueReady`). This gives the CT0 card's T6
`hready` obligation, with `NonSecureCycle` carried from the entry `ChipPremises.nonSecure`. The
proof unfolds the epilogue predicates through their `Iff.rfl` pins under the closed step supplier.
Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0EpilogueCard
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- **T6 (2c).** A user state with debug off and a nonsecure cycle configuration is ready for the
cycle epilogue. -/
theorem epilogueReady_of_off {s : State} (off : Debug.Off s) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) : StepInt.CycleEpilogueReady s := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact (cycleEpilogueReady_iff s).2 ⟨off.speIdle, fun _ => (cycleEndRouting_iff s).2
    ⟨ns.1, ns.2.1, ns.2.2, user.noAArch32Above, user.aa64el0,
      fun e => absurd (user.el0.symm.trans e) (by decide), off.mdscr.1⟩⟩

/-! ### D2049 witness -/

open IsaWitness.Release.Export.LtbCt0Witness in
/-- The hypotheses of `epilogueReady_of_off` hold together at the CT0 witness state `stK true`. -/
theorem epilogueReady_of_off_witness :
    ∃ s : State, Debug.Off s ∧ Debug.UserCtx s ∧ NonSecureCycle s.regs :=
  ⟨stK true, off true, user true, (chip true).nonSecure⟩

end IsaWitness.Release.Export.CT0EpilogueCard
