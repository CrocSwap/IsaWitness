/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Translate.Internal.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.SplitStore
open S3StoreOkSat S3StoreByteCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem lowOk : laneGood 0x20ff8 (translate c1 L (accessOf dacc true) 0xff8#64) = true := by
  decide +kernel

private def stops (a : Alt) : Bool :=
  match a.outcome with
  | .fault _ _ => a.update.isNone
  | _ => false

private theorem highBad :
    lowReads (translate c1 L (accessOf dacc true) 0x1000#64).reads = true ∧
    (translate c1 L (accessOf dacc true) 0x1000#64).alts.all stops = true := by
  decide +kernel

private theorem lowAlt {alt : Alt}
    (h : alt ∈ (translate c1 (memOf s1) (accessOf dacc true) 0xff8#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20ff8 a g p) ∧ alt.update = none := by
  rw [MappedRW.memOf_st] at h
  have g := lowOk
  unfold laneGood at g
  simp only [Bool.and_eq_true, List.all_eq_true] at g
  have hk := g.2 alt h
  simp only [Option.isNone_iff_eq_none] at hk
  obtain ⟨hk, hu⟩ := hk
  refine ⟨?_, hu⟩
  unfold S3ReadTagFreeOkSat.okAtP at hk
  revert hk
  cases alt.outcome with
  | ok pa a g p => intro hk; simp only [beq_iff_eq] at hk; subst hk; exact ⟨a, g, p, rfl⟩
  | fault k l => intro hk; cases hk

end IsaWitness.Chip.GB10.SplitStore
