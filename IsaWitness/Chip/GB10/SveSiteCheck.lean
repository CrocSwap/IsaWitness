/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSiteImage
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveFetchCheck
import all IsaWitness.Chip.GB10.SveWordImage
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

private noncomputable abbrev probe :=
  translate wCfg (fun a => (lookupList (SveFetchExample.descs false) a).getD 0) (accessOf wAcc true) pc

set_option maxHeartbeats 4000000 in
private theorem checked :
    (DcMappedSat.mappedOk probe.alts && probe.residuals.isEmpty &&
      probe.reads.all (fun a => decide (a < 0x3ff9))) = true := by decide +kernel

private theorem translation (w : BitVec 32) :
    translate wCfg (memOf (image w)) (accessOf wAcc true) pc = probe := by
  have bounds := checked
  simp only [Bool.and_eq_true] at bounds
  change translate wCfg (memOf (SveWordExample.st w)) (accessOf wAcc true) pc = probe
  rw [SveWordExample.memOf_st (u := w)]
  apply readSetLocal
  intro a ha i hi
  have h : a < 0x3ff9 := of_decide_eq_true (List.all_eq_true.mp bounds.2 a ha)
  exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (SveWordExample.below w (a + i) (by omega)).symm

end IsaWitness.Chip.GB10.SveSiteExample
