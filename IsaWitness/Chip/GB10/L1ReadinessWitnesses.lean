/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Chip.GB10.StoreWitness
public import IsaWitness.Std.Arch.Debug.Internal.Off.PmuCycleDirect
public import IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns
public import IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop
public import IsaWitness.Std.Kit.Memory.Internal.MemStep
public import IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Std.Arch.Fetch.FetchLocal

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Exception IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.Chip.GB10
open TranslateScope
open Mem.Store
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

noncomputable section

private theorem ready :
    UserReady .«b_uncond_aarch64_instrs_branch_unconditional_immediate» (vheWitness (-1)) :=
  (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«b_uncond_aarch64_instrs_branch_unconditional_immediate» rfl rfl (by decide) (by intro _ floor; cases floor)

public theorem gb10_mem_ready : MemStep.MemReady (vheWitness (-1)) := MemStep.memReady_of ready

public theorem gb10_execution_config : ReadyBtiStep.ExecutionConfig (vheWitness (-1)).regs :=
  ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩

public theorem gb10_transfer_ready (load : Bool) : LdstKit.TransferReady load (vheWitness (-1)) :=
  fun _ => gb10_execution_config

public theorem gb10_cursor_ready (load : Bool) (sz : LdstKit.StructureSize) :
    LdstKit.CursorReady load (0#64, BitVec.ofNat sz.bits 0, 0) (vheWitness (-1)) :=
  ⟨⟨by change (0 : Int) ≤ 0; decide, by change (0 : Int) < 32; decide⟩, gb10_transfer_ready load⟩

public theorem gb10_big_endian_pre : LdstKit.BigEnd.bigEndPre (vheWitness (-1)).regs :=
  ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0⟩

public theorem gb10_direct_pmu_cycle {s : State} (m : MatchesChipFull gb10 s.regs) :
    Debug.Off.PmuCycleDirect s.regs :=
  Or.inl (featureAt_of_commonFeature (matchesChip_of_full m)
    (show gb10.commonFeature .FEAT_AA32EL0 = some false by decide))

public theorem gb10_fetch_read_local (va : BitVec 64) : FetchReadLocal mappedState va none :=
  by simp [FetchReadLocal, OutsideLeafWrite]

public theorem gb10_data_store_acc : DataStoreAcc StoreWitness.storeAcc :=
  ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

public theorem gb10_data_load_acc : DataLoadAcc scopeAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

public theorem gb10_store_plan_ok : PlanOk mappedState 0#64 StoreWitness.storeAcc 8 StoreWitness.storePlan := by
  have hok := List.all_eq_true.mp StoreWitness.storePlan_ok
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have := hok p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  · intro p hp
    have := hok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact Nat.le_of_lt this.2
  · intro i hi c' hc a ha j hj p hp
    have := List.all_eq_true.mp StoreWitness.storePlan_desc i (List.mem_range.mpr hi)
    rw [hc, memOf_mapped] at *
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at this
    exact this a ha j hj p hp

public theorem gb10_translation_fault_shape :
    TranslationFaultShape
      { (default : FaultRecord) with
        statuscode := .Fault_Translation, level := 0, secondstage := false,
        gpcf := { (default : GPCFRecord) with gpf := .GPCF_None }, access := scopeAcc } :=
  ⟨Or.inl rfl, by decide, by decide, rfl, rfl, rfl⟩

end
end IsaWitness.Chip.GB10

