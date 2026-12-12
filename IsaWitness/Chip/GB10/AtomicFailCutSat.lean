/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicFailDoneCut
public import IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.Arch.Translate.Defs.Run
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 1400000

private noncomputable def casAcc : AccessDescriptor :=
  { dacc with read := true, atomicop := true, modop := .MemAtomicOp_CAS, exclusive := false, rcw := false }

private theorem casScope : InScope s1 0#64 casAcc c1 where
  cfg := scope.cfg
  el0 := scope.el0
  nonsecure := scope.nonsecure
  kind := .inl rfl
  plain := d_plain
  s1on := d_s1on
  execEL0 := scope.execEL0
  aarch64 := scope.aarch64
  aa64el0 := scope.aa64el0
  noA32 := scope.noA32
  curSS := scope.curSS
  noSPE := scope.noSPE
  debugQuiet := scope.debugQuiet
  descMem := by
    intro a ha
    rw [reads_acc_irrel c1 (memOf s1) (accessOf casAcc true) (accessOf dacc true) 0#64 rfl] at ha
    exact scope.descMem a ha

private theorem casLeaf {alt : Alt}
    (ha : alt ∈ (translate c1 (memOf s1) (accessOf casAcc true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [memOf_st] at ha
  have chk : (translate c1 (fun x => (lookupList (descs false) x).getD 0) (accessOf casAcc true) 0#64).alts.all
      (fun a => okAt a && a.update.isNone) = true := by decide +kernel
  obtain ⟨ok, hn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chk alt ha)
  refine ⟨?_, Option.isNone_iff_eq_none.mp hn⟩
  unfold okAt at ok
  revert ok
  cases alt.outcome with
  | ok pa a g p => intro h; simp only [beq_iff_eq] at h; subst pa; exact ⟨a,g,p,rfl⟩
  | fault => intro h; contradiction

/-- A real byte CAS expects 1 on a zero-filled writable page. It returns
a mismatch, so the trace contains one read and there are no writes. -/
public theorem cas_fail_sat :
    ∃ (s t : State) (acc : AccessDescriptor) (old : BitVec 8),
      acc.modop = .MemAtomicOp_CAS ∧ 1#8 ≠ old ∧
      (Mem.Call.atomic 0#64 1#8 2#8 acc).run s = .ok old t ∧
      MemDoneCut s t [(false, 0#64, 1)] [] := by
  have atom : Atomic.AtomicAcc casAcc := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have chunks : ∀ alt ∈ (translate c1 (memOf s1) (accessOf casAcc true) 0#64).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Atomic.DataChunk (applyUpdate c1.ee s1.mem alt.update) pa 1 := by
    intro alt ha
    obtain ⟨⟨a,g,p,ok⟩, hu⟩ := casLeaf ha
    refine ⟨_, _, _, _, ok, by decide +kernel, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [hu, applyUpdate, get?_st]
    exact ⟨0, by decide +kernel⟩
  have noStore : featureAt s1.regs .FEAT_MTE_STORE_ONLY = false := by decide +kernel
  have le : LdstKit.bigEnd s1.regs = false := by decide +kernel
  have ac : TypedMem.Access 0#64 1 casAcc true :=
    ⟨d_el0, ⟨.inl rfl, scope.nonsecure, d_plain⟩, rfl, .inl rfl, by decide⟩
  obtain ⟨v, t, hr, post⟩ := Mem.atomicCallPlan_holds s1 0#64 casAcc c1 1 1#8 2#8 casScope atom
    noMTE2 noStore le ac.width (by decide +kernel) chunks
  have ne : 1#8 ≠ v := by
    intro eq
    obtain ⟨a, ha, pa, _, _, _, ok, vals, _⟩ := post
    obtain ⟨⟨_,_,_, ho⟩, hu⟩ := casLeaf ha
    rw [ho] at ok
    cases ok
    have h := vals 0 (by decide)
    rw [hu, applyUpdate, get?_st, ← eq] at h
    exact (by decide +kernel : (lookupList (descs false) (0x20000 + 0)) ≠ some ((1#8).extractLsb' 0 8)) h
  exact ⟨s1,t,casAcc,v,rfl,ne,hr,TypedMem.atomicFail_doneCut dataBacked memPremises wbHost mappedWB
    split_disjoint s1_inv ac casScope atom noStore le (by decide +kernel) chunks rfl ne hr⟩

end IsaWitness.Chip.GB10.SplitStore

