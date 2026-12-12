/- SPDX-License-Identifier: Apache-2.0 -/
module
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
namespace IsaWitness.Chip.GB10.SveWordExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private noncomputable abbrev result (u : BitVec 32) :=
  translate wCfg (fun a => (lookupList (descs u) a).getD 0) (accessOf wAcc true) 0#64

private def tableReads (u : BitVec 32) (rs : List Nat) : Bool :=
  rs.all fun a => (List.range 8).all fun i =>
    (lookupList (descs u) (a + i)).isSome && (a + i) >>> 16 != GIC_BASE.toNat &&
      (a + i) >>> 16 != UART_BASE.toNat

private theorem bounds :
    (SveFetchExample.result false).reads.all (fun a => decide (a < 0x4000)) = true := by
  decide +kernel

private theorem restrict_read (u : BitVec 32) :
    result u = SveFetchExample.result false := by
  apply readSetLocal
  intro a ha i hi
  have h : a < 0x4000 := of_decide_eq_true (List.all_eq_true.mp bounds a ha)
  exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (below u (a + i) (by omega)).symm

private theorem check_ok (u : BitVec 32) :
    DcMappedSat.mappedOk (result u).alts = true ∧ (result u).residuals.isEmpty = true ∧
    tableReads u (result u).reads = true := by
  rw [restrict_read]
  obtain ⟨ha,hr,hd⟩ := SveFetchExample.check_ok false
  refine ⟨ha,hr,List.all_eq_true.mpr ?_⟩
  intro a ha
  have h : a < 0x4000 := of_decide_eq_true (List.all_eq_true.mp bounds a ha)
  refine List.all_eq_true.mpr ?_
  intro i hi
  have lt := List.mem_range.mp hi
  rw [below u _ (by omega)]
  exact List.all_eq_true.mp (List.all_eq_true.mp hd a ha) i hi

end IsaWitness.Chip.GB10.SveWordExample
