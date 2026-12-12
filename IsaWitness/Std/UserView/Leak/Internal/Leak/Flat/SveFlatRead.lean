/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.Std.Arch.Memory.Internal.CallPlan
public import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Defs.CallPlan
import all IsaWitness.Std.Kit.Translate.Internal.View

public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatDefs
public import IsaWitness.Std.Arch.Memory.Internal.SveFlatReadPlan
import all IsaWitness.Std.Arch.Memory.Internal.CallPlan
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatRead
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

public theorem read_flatS {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {v : BitVec (1 * 8)} (hR : ReadReadyS s va acc) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.read va 1 acc).run s = .ok v t) :
    (∀ i < 1, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8)) ∧
    (∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨C, plan, I, A, M, planEq, planOk, backed, little, hlow⟩ := hR
  have al := Mem.Store.isAligned_one va
  obtain ⟨v₀, t₀, hExec, regs, bytes, mem, -⟩ := Mem.Store.readQuantity_planV2 (hi := false)
    I A M (.inl rfl) (Mem.Store.inQuantity16_of_aligned (.inl rfl) al) al
    (by simp) planEq planOk backed little
  change Mem_read va 1 acc s = .ok v t at hrun
  rw [Mem.Store.memRead_eq va 1 acc (.inl rfl), Mem.Store.memReadPair_model va 1 acc false (.inl rfl)] at hrun
  cases hrun.symm.trans hExec
  have config := fun x => IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x regs
  have hcfg : ∀ i < 1, cfgAt s (va + BitVec.ofNat 64 i) = some C := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using I.cfg
  have hfetch : (accessOf acc true).fetch = false := by
    unfold accessOf
    rcases A.data with h | h | h <;> rw [h] <;> rfl
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · rw [FlatCore.planByte_el0Read planEq hcfg hfetch planOk backed i hi, bytes i hi]
  · have hxC : cfgAt s x = some C := by
      rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
      exact I.cfg
    have hlen := Mem.Store.readPlan_length planEq
    refine (Mem.Store.storeLocality'_holds s t (fun _ => False) (plan.filterMap Prod.snd) x C (config x)
      (readPlan_validUpdates planEq hcfg) ?_ hxC (fun _ _ _ _ h => h) ?_).1
    · intro a _
      rw [mem]
      unfold Mem.Store.planUpd
      rw [List.take_of_length_le (by omega), ← planFold_eq]
    · intro pa hpa
      refine ⟨id, fun U hU k hk => ?_⟩
      obtain ⟨p, hp, hpU⟩ := List.mem_filterMap.mp hU
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hj' : j < 1 := by omega
      have e := Mem.Store.readPlan_entry planEq hj'
      unfold Mem.Store.readAt? at e
      rw [hcfg j hj'] at e
      simp only [Option.bind_eq_bind, Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some] at e
      have e' : okResult (translate C (memOf s)
          { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va 1 }
          (va + BitVec.ofNat 64 j)) = some (plan[j].1, some U) := by rw [e, ← hpU]
      have hr := FlatCore.upd_addr_mem_reads _ _ _ _ e'
      rw [Mem.Store.reads_acc_irrel C (memOf s)
        { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va 1 } Mem.Store.readAccess
        (va + BitVec.ofNat 64 j) rfl] at hr
      exact hdis x (va + BitVec.ofNat 64 j) C pa (hcfg j hj') hpa U.addr hr k hk

end IsaWitness.Std.Leak.FlatRead
