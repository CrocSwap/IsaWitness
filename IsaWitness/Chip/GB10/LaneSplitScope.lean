/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord

import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

private noncomputable abbrev simd := rd .AccessType_ASIMD false false

-- CORE: the read descriptor stays fixed while the virtual page and table reads change.
private theorem simdScope (va : BitVec 64) (lo : va.getLsbD 55 = false)
    (walk : readsOk (translate c1 L (accessOf r0 true) va).reads = true) :
    InScope s1 va simd c1 :=
  { scope8 .AccessType_ASIMD (.inr rfl) with
    cfg := cfgLow va lo
    descMem := (scopeAt va (cfgLow va lo) walk).descMem }

private theorem firstScope : InScope s1 0xff8#64 simd c1 :=
  simdScope _ (by decide) (by decide +kernel)

private theorem nextScope : InScope s1 0x1000#64 simd c1 :=
  simdScope _ (by decide) (by decide +kernel)

private def faulted (a : Translate.Alt) : Bool :=
  match a.outcome with
  | .fault _ _ => true
  | _ => false

private theorem nextFault (a : Translate.Alt)
    (ha : a ∈ (translate c1 (memOf s1) (accessOf simd true) 0x1000#64).alts) :
    ∃ k l, a.outcome = .fault k l := by
  rw [MappedRW.memOf_st] at ha
  have all : (translate c1 L (accessOf simd true) 0x1000#64).alts.all faulted = true := by decide +kernel
  have ok := List.all_eq_true.mp all a ha
  unfold faulted at ok
  split at ok
  · exact ⟨_, _, by assumption⟩
  · contradiction

private theorem firstOK {a : Translate.Alt}
    (ha : a ∈ (translate c1 (memOf s1) (accessOf simd true) 0xff8#64).alts) :
    (∃ atts ng gp, a.outcome = .ok 0x20ff8 atts ng gp) ∧ a.update = none := by
  rw [MappedRW.memOf_st] at ha
  have all : (translate c1 L (accessOf simd true) 0xff8#64).alts.all
      (fun a => okAtP 0x20ff8 a && a.update.isNone) = true := by decide +kernel
  have h := List.all_eq_true.mp all a ha
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, hu⟩ := h
  refine ⟨?_, Option.isNone_iff_eq_none.mp hu⟩
  unfold okAtP at ok
  cases e : a.outcome with
  | ok pa attrs ng gp =>
    rw [e] at ok
    simp at ok
    subst pa
    exact ⟨_, _, _, rfl⟩
  | fault => rw [e] at ok; cases ok

public theorem scopeSat : ∃ (s : State) (acc : AccessDescriptor) (c : Cfg),
    acc.acctype = .AccessType_ASIMD ∧ InScope s 0xff8#64 acc c ∧ InScope s 0x1000#64 acc c ∧
    (∀ a ∈ (translate c (memOf s) (accessOf acc true) 0xff8#64).alts,
      (∃ attrs ng gp, a.outcome = .ok 0x20ff8 attrs ng gp) ∧ a.update = none) ∧
    (∀ a ∈ (translate c (memOf s) (accessOf acc true) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l) :=
  ⟨s1, simd, c1, rfl, firstScope, nextScope, fun _ h => firstOK h, nextFault⟩

end IsaWitness.Chip.GB10.LaneSplit

