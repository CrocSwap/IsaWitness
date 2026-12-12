/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.Std.Arch.Memory.Internal.CallPlan
public import IsaWitness.Std.Arch.Memory.Internal.PlanLocality
public import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Defs.CallPlan
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Memory.Defs.StoreLocal

public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatDefs
public import IsaWitness.Std.Arch.Memory.Internal.SveFlatWritePlan
import all IsaWitness.Std.Arch.Memory.Internal.CallPlan
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatWrite
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

public theorem write_flatS {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {w : BitVec (1 * 8)} (hW : WriteReadyS s va acc)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range 1).map (va.toNat + ·))) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.write va 1 acc w).run s = .ok () t) :
    (∀ i < 1, el0ReadByte? t (va + BitVec.ofNat 64 i) =
      some ((w.cast (Nat.mul_comm 1 8)).extractLsb' (8 * i) 8)) ∧
    (∀ y : BitVec 64, y.getLsbD 55 = false → (∀ x ∈ (List.range 1).map (va.toNat + ·), y.toNat % 2 ^ 56 ≠ x % 2 ^ 56) →
      el0ReadByte? t y = el0ReadByte? s y) := by
  obtain ⟨C, plan, I, A, M, planEq, planOk, little, hlow⟩ := hW
  have al := Mem.Store.isAligned_one va
  obtain ⟨t₀, hExec, config, mem, -⟩ := Mem.Store.storeDataAlignedPlanV2 s va acc 1 false false w C plan
    I A M (.inl rfl) al (Mem.Store.inQuantity16_of_aligned (.inl rfl) al) planEq
    planOk.1 planOk.2.1 planOk.2.2 (by simp) little (by simp)
  have hw : Mem_set__2 va 1 acc false false w s = .ok () t := by
    change Mem_set va 1 acc w s = .ok () t at hrun
    simpa only [Mem_set, Sail.BitVec.castWidth_eq] using hrun
  cases hw.symm.trans hExec
  have hwrap : va.toNat + 1 ≤ 2 ^ 64 := va.isLt
  have hcfg : ∀ i < 1, cfgAt s (va + BitVec.ofNat 64 i) = some C := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using I.cfg
  have hlen : plan.length = 1 := by
    unfold Mem.Store.writePlan at planEq
    rw [Mem.Store.mapM_length _ _ _ planEq, List.length_range]
  have hget : ∀ j < 1, plan.getD j (0, none) = plan[j]! := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpa : ∀ j < 1, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 := fun j hj => by
    rw [← hget j hj]; exact entryPA planEq hcfg hj
  have hmemList : ∀ j < 1, (va + BitVec.ofNat 64 j).toNat ∈ (List.range 1).map (va.toNat + ·) := fun j hj => by
    rw [toNat_add_small va j (by omega)]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  -- every plan entry is some entry `j`
  have hentry : ∀ p ∈ plan, ∃ j < 1, p = plan[j]! := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]⟩
  -- a leaf update of entry `j` is at a descriptor of `va + j`'s walk
  have hupdReads : ∀ j < 1, ∀ U, plan[j]!.2 = some U →
      U.addr ∈ (translate C (memOf s) Mem.Store.readAccess (va + BitVec.ofNat 64 j)).reads := by
    intro j hj U hU
    have e := writeEntry planEq hcfg hj
    rw [hget j hj] at e
    have e' : okResult (translate C (memOf s)
        { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va 1 }
        (va + BitVec.ofNat 64 j)) = some (plan[j]!.1, some U) := by rw [e, ← hU]
    have hr := FlatCore.upd_addr_mem_reads _ _ _ _ e'
    rwa [Mem.Store.reads_acc_irrel C (memOf s)
      { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va 1 } Mem.Store.readAccess
      (va + BitVec.ofNat 64 j) rfl] at hr
  have hplanOk3 : ∀ j < 1, ∀ a ∈ (translate C (memOf s) Mem.Store.readAccess (va + BitVec.ofNat 64 j)).reads,
      ∀ k < 8, ∀ p ∈ plan, p.1 ≠ a + k := by
    intro j hj a ha k hk p hp
    have hf : (accessOf acc true).fetch = false := by
      unfold accessOf; rcases A.data with h | h | h <;> rw [h] <;> rfl
    rw [Mem.Store.reads_acc_irrel C (memOf s) Mem.Store.readAccess (accessOf acc true) _ hf.symm] at ha
    exact planOk.2.2 j hj C (hcfg j hj) a ha k hk p hp
  refine ⟨fun i hi => ?_, fun y hy hyn => ?_⟩
  · have hiC := hcfg i hi
    have hv := Mem.Store.writePlan_validUpdates planEq hcfg
    let us := plan.filterMap Prod.snd
    let values := fun i => (w.cast (Nat.mul_comm 1 8)).extractLsb' (8 * i) 8
    have hkeyMem : plan[i]! ∈ plan := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    -- (A) the stored byte
    have hA : t.mem[plan[i]!.1]? = some (values i) := by
      rw [mem]
      have := storeFold_at C.ee values plan 0 s.mem plan[i]!.1 i (by omega) rfl
        (fun j hj hji _ => hji (by omega))
        (fun p hp U hU k hk => by
          obtain ⟨j, hj, rfl⟩ := hentry p hp
          exact (hplanOk3 j hj U.addr (hupdReads j hj U hU) k hk _ hkeyMem))
      simpa [values] using this
    -- (B) the translation at `t` is the one on the updated descriptors
    have hT : ∀ acc' : Access, acc'.fetch = false →
        translate C (memOf t) acc' (va + BitVec.ofNat 64 i) =
          translate C (Mem.Store.applyUs C.ee (memOf s) us) acc' (va + BitVec.ofNat 64 i) := by
      intro acc' hf
      apply readSetLocal
      intro a ha k hk
      rw [(Mem.Store.translate_after_updates C (memOf s) us hv acc' _).1,
        Mem.Store.reads_acc_irrel C _ acc' Mem.Store.readAccess _ hf] at ha
      have hmU : (fun a => (us.foldl (fun M u => applyUpdate C.ee M (some u)) s.mem).getD a 0) =
          Mem.Store.applyUs C.ee (memOf s) us := Mem.Store.memOf_fold C.ee us s.mem
      show Mem.Store.applyUs C.ee (memOf s) us (a + k) = t.mem.getD (a + k) 0
      rw [← hmU]
      show (us.foldl (fun M u => applyUpdate C.ee M (some u)) s.mem).getD (a + k) 0 = t.mem.getD (a + k) 0
      rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
      have := Mem.Store.storeFold_outside_data C.ee values plan (a + k) s.mem
        (fun p hp he => hplanOk3 i hi a ha k hk p hp he)
      simp only [Std.ExtHashMap.get?_eq_getElem?] at this
      rw [mem, this]
    have hRd := hT { fetch := false, read := true, write := false, aligned := true } rfl
    have hfst := (Mem.Store.translate_after_updates C (memOf s) us hv
      { fetch := false, read := true, write := false, aligned := true } (va + BitVec.ofNat 64 i)).2
    have hreadsT := (Mem.Store.translate_after_updates C (memOf s) us hv
      { fetch := false, read := true, write := false, aligned := true } (va + BitVec.ofNat 64 i)).1
    rw [← hRd] at hfst hreadsT
    have hpaS := hpa i hi
    unfold el0ReadPA? at hpaS
    rw [hiC] at hpaS
    simp only [Option.bind_eq_bind, Option.bind_some] at hpaS
    cases h1 : okResult (translate C (memOf s) { fetch := false, read := true, write := false, aligned := true }
        (va + BitVec.ofNat 64 i)) with
    | none => rw [h1] at hpaS; cases hpaS
    | some p1 =>
      obtain ⟨pa1, u1⟩ := p1
      rw [h1] at hpaS hfst
      simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hpaS
      subst hpaS
      cases h2 : okResult (translate C (memOf t) { fetch := false, read := true, write := false, aligned := true }
          (va + BitVec.ofNat 64 i)) with
      | none => rw [h2] at hfst; cases hfst
      | some p2 =>
        obtain ⟨pa2, u2⟩ := p2
        rw [h2] at hfst
        simp only [Option.map_some, Option.some.injEq] at hfst
        subst hfst
        unfold el0ReadByte?
        rw [config, hiC]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [h2]
        simp only [Option.bind_some, planOk.1 _ hkeyMem, need, Bool.not_false, ↓reduceIte]
        -- the read's own leaf update avoids the stored byte
        have hU : (applyUpdate C.ee t.mem u2)[plan[i]!.1]? = t.mem[plan[i]!.1]? := by
          cases u2 with
          | none => rfl
          | some U =>
            have hr := FlatCore.upd_addr_mem_reads _ _ _ _ h2
            rw [hreadsT, Mem.Store.reads_acc_irrel C (memOf s)
              { fetch := false, read := true, write := false, aligned := true } Mem.Store.readAccess _ rfl] at hr
            have := Mem.Store.fold_get?_out C.ee [U] t.mem plan[i]!.1 (fun U' hU' k hk => by
              simp only [List.mem_singleton] at hU'
              subst hU'
              exact hplanOk3 i hi U'.addr hr k hk _ hkeyMem)
            simpa using this
        simp only [Std.ExtHashMap.get?_eq_getElem?, hU, hA]
        rfl
  · have hyC : cfgAt s y = some C := by
      rw [UserView.cfgAt_sameVARange s y va (by rw [hy, hlow])]
      exact I.cfg
    refine (Mem.Store.storeFold_locality (fun i => (w.cast (Nat.mul_comm 1 8)).extractLsb' (8 * i) 8) planEq hcfg
      (config y) hyC mem ?_ ?_).1
    · intro a ha k hk p hp hpe
      obtain ⟨j, hj, rfl⟩ := hentry p hp
      exact hdis (va + BitVec.ofNat 64 j) y C _ hyC (hpa j hj) a ha k hk hpe
    · intro pa hpaY
      refine ⟨fun p hp hpe => ?_, fun U hU k hk => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := hentry p hp
        have := hinj (va + BitVec.ofNat 64 j) (hmemList j hj) y pa (by rw [hpa j hj, hpe]) hpaY
        exact hyn _ (hmemList j hj) this
      · obtain ⟨p, hp, hpU⟩ := List.mem_filterMap.mp hU
        obtain ⟨j, hj, rfl⟩ := hentry p hp
        exact hdis y (va + BitVec.ofNat 64 j) C pa (hcfg j hj) hpaY U.addr (hupdReads j hj U hpU) k hk

end IsaWitness.Std.Leak.FlatWrite
