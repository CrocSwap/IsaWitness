/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrame
/-!
# `cfgLocs`: the configuration locations a cycle must not write (M1a P5-2b, Doug D1746, D306)

The registers read by the parts of `CycleReadyKept` that hold at the cycle start but not at the
end of the program (`ExecW` gives the rest at `sMid`): the census (`CensusReady`), the
transaction state (`noTx`), the OS-lock catch (`CatchQuiet`), the S3 scope atoms
(`CfgScope`) and the emulator opcode (`ModelEmulatorOff`). `SEE` is NOT here: every form declares
a `SEE` write, so it would make `FormAvoids` fail for every word; the cycle starts and ends at the
D306 SEE reset (`seeReset`, `CycleKeepsUser`) instead.
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull IsaWitness.Std
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

/-- The configuration locations of M1a's `CycleKeepsUser` (`SEE ∉ cfgLocs`). -/
def cfgLocs : List Loc :=
  [.field .FeatureImpl, .field .TSTATE, .field .«__emulator_termination_opcode»,
   .bBitVec_64 .OSECCR_EL1, .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMUSERENR_EL0,
   .bInt .NUM_BREAKPOINTS, .bInt .«__num_ctx_breakpoints», .bInt .NUM_WATCHPOINTS,
   .bInt .NUM_PMU_COUNTERS, .bInt .«__supported_pa_size», .bBitVec_64 .DCZID_EL0,
   .bBitVec_64 .BRBIDR0_EL1, .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2, .bBitVec_64 .MAIR_EL3,
   .bBitVec_64 .GPCCR_EL3]

theorem cfgLocs_reach : ∀ l ∈ cfgLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by
  decide +kernel

theorem cfgLocs_end : ∀ l ∈ cfgLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

end IsaWitness.Std.Cycle.InstrFrame
