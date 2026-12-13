/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatRead
set_option autoImplicit false

private theorem planFold_eq (ee : Bool) (plan : List (Nat × Option LeafUpdate))
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    (plan.filterMap Prod.snd).foldl (fun m u => applyUpdate ee m (some u)) mem =
      plan.foldl (fun m p => applyUpdate ee m p.2) mem := by
  induction plan generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨_, update⟩
    cases update with
    | none => exact ih mem
    | some u => exact ih (applyUpdate ee mem (some u))

private theorem readPlan_validUpdates {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.readPlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c) :
    Mem.Store.ValidUpdates (memOf s) c (plan.filterMap Prod.snd) := by
  let entry := fun i => plan.getD i (0, none)
  unfold Mem.Store.readPlan at hplan
  have size : plan.length = n := by rw [Mem.Store.mapM_length _ _ _ hplan, List.length_range]
  have enumerated : (List.range n).map entry = plan := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, size]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, entry, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some]
  have updates : Mem.Store.pus entry n = plan.filterMap Prod.snd := by
    rw [← enumerated]
    simp only [Mem.Store.pus, List.filterMap_map, Function.comp_def]
  rw [← updates]
  apply Mem.Store.valid_pus c (memOf s)
      { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
    va n entry ?_ n (Nat.le_refl _)
  intro i hi
  have h := Mem.Store.mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
  simp only [List.getElem_range, Mem.Store.readAt?, hcfg i hi, Option.bind_eq_bind,
             Option.bind_some] at h
  exact h

public section

/-- **The read case.** A plan-ready read: its bytes are visible, byte `i` of the value is the user
    view of `va + i`,
and every lower-half user-view byte is unchanged. -/
theorem read_flat {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t)) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8)) ∧
    (∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, planOk, backed, little, ordered, _,
          hlow⟩ :=
    hR
  obtain ⟨v', t', hP, hR', -, -, config, bytes, mem, -⟩ :=
    Mem.Store.readCallPlan_holds s va acc n pair C plan I A M size pairSize scope planEq planOk
        backed little ordered
  have heq : v = v' ∧ t = t' := by
    rcases hrun with h | ⟨hp, h⟩
    · have := h.symm.trans hP
      cases this
      exact ⟨rfl, rfl⟩
    · have := h.symm.trans (hR' hp)
      cases this
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := heq
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have hfetch : (accessOf acc true).fetch = false := by
    unfold accessOf
    rcases A.data with h | h <;> rw [h] <;> rfl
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
      have hj' : j < n := by omega
      have e := Mem.Store.readPlan_entry planEq hj'
      unfold Mem.Store.readAt? at e
      rw [hcfg j hj'] at e
      simp only [Option.bind_eq_bind, Option.bind_some, List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem hj,
        Option.getD_some] at e
      have e' : okResult (translate C (memOf s)
          { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
          (va + BitVec.ofNat 64 j)) = some (plan[j].1, some U) := by rw [e, ← hpU]
      have hr := FlatCore.upd_addr_mem_reads _ _ _ _ e'
      rw [Mem.Store.reads_acc_irrel C (memOf s)
        { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
            Mem.Store.readAccess
        (va + BitVec.ofNat 64 j) rfl] at hr
      exact hdis x (va + BitVec.ofNat 64 j) C pa (hcfg j hj') hpa U.addr hr k hk

end

end IsaWitness.Std.Leak.FlatRead
