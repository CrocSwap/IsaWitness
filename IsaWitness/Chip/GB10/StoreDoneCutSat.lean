/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.TypedWriteEventsSat
public import IsaWitness.Chip.GB10.SplitStoreInjective
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
import all IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt

/-!
# A48: an actual GB10 store is a completed memory cut (D378 l6facts, modsys)

`store_done_cut_sat`: the actual eight-byte store of `typed_write_events_sat` (`writePO 0 8`, on the mapped GB10
state `MappedRW.st false`) is `MemDoneCut s t [(true, 0, 8)] (byteWrites 0 v 8)`. The proof goes through
`memStore_doneCut_of_events`:
- `WriteReady` at the store state: the write plan and per-byte scope, as in `FlatV1Sat`
- the mapped injectivity and descriptor separation of `SplitStoreInjective` (the same state)
- the events of `typed_write_events_sat`
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
open IsaWitness.Std.Leak

private noncomputable abbrev memF : PhysMem := fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0

private noncomputable def planR : Option (List (Nat × Option LeafUpdate)) :=
  (List.range 8).mapM fun i => (cfgAt s1 (0#64 + BitVec.ofNat 64 i)).bind fun c =>
    okResult (translate c memF { fetch := false, read := false, write := true, aligned := true }
      (0#64 + BitVec.ofNat 64 i))

private theorem writePlan_eqR : writePlan s1 0#64 8 = planR := by
  unfold writePlan writeAt? planR
  rw [MappedRW.memOf_st]
  rfl

private theorem planR_isSome : planR.isSome = true := by decide +kernel

private noncomputable def planS : List (Nat × Option LeafUpdate) := planR.get planR_isSome

private theorem planS_eq : writePlan s1 0#64 8 = some planS := by
  rw [writePlan_eqR]; exact (Option.some_get _).symm

private theorem planS_ok : planS.all (fun p => !isMMIO p.1 && decide (p.1 + 1 < 2 ^ 56)) = true := by
  decide +kernel

private theorem planS_desc : (List.range 8).all (fun i => match cfgAt s1 (0#64 + BitVec.ofNat 64 i) with
    | none => true
    | some c' => (translate c' memF (accessOf dacc true) (0#64 + BitVec.ofNat 64 i)).reads.all fun a =>
        (List.range 8).all fun j => planS.all fun p => p.1 != a + j) = true := by
  decide +kernel

private theorem planS_planOk : PlanOk s1 0#64 dacc 8 planS := by
  have hok := List.all_eq_true.mp planS_ok
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun i hi c' hc a ha j hj p hp => ?_⟩
  · have := hok p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this.1
  · have := hok p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    omega
  · have h := List.all_eq_true.mp planS_desc i (List.mem_range.mpr hi)
    rw [hc] at h
    rw [MappedRW.memOf_st] at ha
    have h2 := List.all_eq_true.mp h a ha
    have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
    have h4 := List.all_eq_true.mp h3 p hp
    simpa using h4

private theorem bit55R (i : Nat) (hi : i < 8) : (0#64 + BitVec.ofNat 64 i).getLsbD 55 = (0#64).getLsbD 55 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem readsSameR : (List.range 8).all (fun i =>
    (translate c1 memF (accessOf dacc true) (0#64 + BitVec.ofNat 64 i)).reads ==
      (translate c1 memF (accessOf dacc true) 0#64).reads) = true := by
  decide +kernel

private theorem byteScopeR (i : Nat) (hi : i < 8) : InScope s1 (0#64 + BitVec.ofNat 64 i) dacc c1 where
  cfg := by rw [UserView.cfgAt_sameVARange s1 _ 0#64 (bit55R i hi)]; exact scope.cfg
  el0 := scope.el0
  nonsecure := scope.nonsecure
  kind := scope.kind
  plain := scope.plain
  s1on := scope.s1on
  execEL0 := scope.execEL0
  aarch64 := scope.aarch64
  aa64el0 := scope.aa64el0
  noA32 := scope.noA32
  curSS := scope.curSS
  noSPE := scope.noSPE
  debugQuiet := scope.debugQuiet
  descMem := fun a ha => by
    have h := beq_iff_eq.mp (List.all_eq_true.mp readsSameR i (List.mem_range.mpr hi))
    have e : memOf s1 = memF := MappedRW.memOf_st
    simp only [e, h] at ha
    exact scope.descMem a (by rw [e]; exact ha)

private theorem writeReadyR : WriteReady s1 0#64 dacc 8 false false := by
  have data : DataStoreAcc dacc :=
    ⟨.inl rfl,rfl,rfl,d_splain.1,d_splain.2.1,d_splain.2.2.2.2.2⟩
  have little := of_decide_eq_true (List.all_eq_true.mp MappedRW.little0 dacc.acctype
    (MappedRW.mem_accTypes dacc.acctype))
  exact ⟨c1, planS, scope, data, MappedRW.memPremises, by decide, by simp, byteScopeR, planS_eq, planS_planOk,
    little, fun h => by simp [d_splain.2.2.1, d_splain.2.2.2.1, d_splain.2.2.2.2.1] at h, by decide, by decide⟩

public section

/-- **A48 `StoreDoneCutSat`**: an actual mapped GB10 eight-byte store is a completed memory cut. -/
theorem store_done_cut_sat :
    ∃ (s t : State) (acc : AccessDescriptor),
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      MemDoneCut s t [(true, 0#64, 8)] (byteWrites 0#64 ((0 : BitVec (8 * 8)).cast (Nat.mul_comm 8 8)) 8) := by
  have width : SizeOK 8 := by unfold SizeOK; decide
  have q : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have data : DataStoreAcc dacc :=
    ⟨.inl rfl,rfl,rfl,d_splain.1,d_splain.2.1,d_splain.2.2.2.2.2⟩
  have little := of_decide_eq_true (List.all_eq_true.mp MappedRW.little0 dacc.acctype
    (MappedRW.mem_accTypes dacc.acctype))
  obtain ⟨_, t, ok, _⟩ := memSet2_aligned_run (n := 8) false 0 scope store
    MappedRW.memPremises width (by decide) q little (hall true 8 (by decide)) rfl
  obtain ⟨_, p, e⟩ := write2_bytes witFp rfl MappedRW.dataBacked MappedRW.memPremises
    wbHost mappedWB d_el0 ⟨data.data, scope.nonsecure, d_plain⟩ data 0#64 8 false 0
    width (by simp) (fun _ => by decide) s1 () t s1_inv ok
  refine ⟨s1, t, dacc, ok, ?_⟩
  exact memStore_doneCut_of_events writeReadyR (SplitStore.split_inj _) SplitStore.split_disjoint (by decide)
    (.inl ok) ⟨p, fun b => (e b).trans (Rel2.accBytes_one true 0#64 8 b).symm⟩

end

end IsaWitness.Chip.GB10.S3StoreOkSat
