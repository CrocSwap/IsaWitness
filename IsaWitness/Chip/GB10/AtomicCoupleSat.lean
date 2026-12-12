/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicReplay
import all IsaWitness.Std.UserView.ProjStep.Defs
public import IsaWitness.Std.Cycle.Proof.AtomicSuccessDoneCut
import all IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Chip.GB10.AtomicFailCutSat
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
open IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 1400000

public theorem cas_coupled_sat (f : State) (init : imageByte f 0#64 = 0#8) :
    ∃ (s t g : State) (acc : AccessDescriptor), acc.modop = .MemAtomicOp_CAS ∧
      el0ReadByte? s 0#64 = some (imageByte f 0#64) ∧
      (Mem.Call.atomic 0#64 0#8 2#8 acc).run s = .ok 0#8 t ∧
      atomicHandler (.mem (.atomic 0#64 0#8 2#8 acc)) f = .ok 0#8 g ∧
      imageByte g 0#64 = 2#8 ∧
      CutCoupled atomicHandler plainAccsR atomicWritesR
        (.call (fun _ => .mem (.atomic 0#64 0#8 2#8 acc)) (fun _ => .done)) s f := by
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
  obtain ⟨v, t, hr, post⟩ := Mem.atomicCallPlan_holds s1 0#64 casAcc c1 1 0#8 2#8 casScope atom
    noMTE2 noStore le ac.width (by decide +kernel) chunks
  have zero : v = 0#8 := by
    obtain ⟨a, ha, pa, _, _, _, ok, vals, _⟩ := post
    obtain ⟨⟨_,_,_, ho⟩, hu⟩ := casLeaf ha
    rw [ho] at ok
    cases ok
    have h := vals 0 (by decide)
    rw [hu, applyUpdate, get?_st] at h
    have z : lookupList (descs false) (0x20000 + 0) = some 0#8 := by decide +kernel
    rw [z] at h
    simpa using (Option.some.inj h).symm
  subst v
  have vals := (TypedMem.cas_aligned_cutV3 dataBacked memPremises wbHost mappedWB split_disjoint
    s1_inv ac casScope atom noStore le (by decide +kernel) chunks (split_inj _) (by decide) rfl hr).1
  have before : el0ReadByte? s1 0#64 = some 0#8 := by simpa using vals 0 (by decide)
  let g := atomicImage f [(0#64, 2#8)]
  have h0 : atomicOperand f 0#64 8 = 0#8 := by
    change f.mem.getD 0 0 = 0#8 at init
    simp [atomicOperand, FlatLE.leVal, List.range_succ]
    exact init
  have hf : atomicHandler (.mem (.atomic 0#64 0#8 2#8 casAcc)) f = .ok 0#8 g := by
    change EStateM.Result.ok (atomicOperand f 0#64 8)
      (atomicImage f (atomicWritesR f.regs (.mem (.atomic 0#64 0#8 2#8 casAcc))
        (atomicOperand f 0#64 8))) = _
    rw [h0]
    rfl
  refine ⟨s1, t, g, casAcc, rfl, by rw [init, before], hr, hf, ?_, ?_⟩
  · simp [imageByte, g, atomicImage]
  · exact TypedMem.coupleCAS dataBacked memPremises wbHost mappedWB split_disjoint s1_inv ac
      casScope atom noStore le (by decide +kernel) chunks (split_inj _) (by decide) rfl hr hf
      (by rw [CutCoupled]; trivial)

end IsaWitness.Chip.GB10.SplitStore

