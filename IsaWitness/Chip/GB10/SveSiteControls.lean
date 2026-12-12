/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveFetchRam
import all IsaWitness.Chip.GB10.SveFetchCheck
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveSiteExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem debug :
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) (image 0) = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (image 0).regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) (image 0) = some false := by
  have present : (runVal (AArch64_GenerateDebugExceptions ()) (image 0)).isSome = true := by
    decide +kernel
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp present
  exact ⟨⟨g,hg,Or.inr mde0⟩,by rfl⟩

private theorem security : runVal (CurrentSecurityState ()) (image 0) = some wAcc.ss := by
  rw [accNS]; rfl

private theorem enabled1 :
    runVal (AArch64_S1Enabled wCfg.regime wAcc.acctype) (image 0) = some true := by
  decide +kernel

private theorem access0 : ifetchAcc (image 0) = some wAcc := by rfl

end IsaWitness.Chip.GB10.SveSiteExample
