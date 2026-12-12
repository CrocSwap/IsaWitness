/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchImage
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
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private noncomputable abbrev result (u : Bool) :=
  translate wCfg (fun a => (lookupList (descs u) a).getD 0) (accessOf wAcc true) 0#64

private def tableReads (u : Bool) (rs : List Nat) : Bool :=
  rs.all fun a => (List.range 8).all fun i =>
    (lookupList (descs u) (a + i)).isSome && (a + i) >>> 16 != GIC_BASE.toNat &&
      (a + i) >>> 16 != UART_BASE.toNat

private noncomputable def good (u : Bool) : Bool :=
  let r := result u
  DcMappedSat.mappedOk r.alts && r.residuals.isEmpty && tableReads u r.reads

set_option maxHeartbeats 4000000 in
private theorem register_ok : good false = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem memory_ok : good true = true := by decide +kernel

private theorem check_ok (u : Bool) :
    DcMappedSat.mappedOk (result u).alts = true ∧ (result u).residuals.isEmpty = true ∧
    tableReads u (result u).reads = true := by
  have h : good u = true := by cases u; exact register_ok; exact memory_ok
  simpa only [good, Bool.and_eq_true, and_assoc] using h

end IsaWitness.Chip.GB10.SveFetchExample
