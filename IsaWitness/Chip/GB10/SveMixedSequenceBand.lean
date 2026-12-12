/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedRetryIntersection
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_sequence_band {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (
        ∀ (α : Type) (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          steps.Pairwise (fun a b => b.1 < a.1) →
          ∀ (pre : List (Nat × (BitVec 64 → α))) op post, steps = pre ++ op :: post →
            ∀ (i : Nat) (hi : i < ys.length), i < op.1 →
              (∀ next, post.head? = some next → next.1 ≤ i) →
              steps.foldl copy old (addr ys[i]) = op.2 (addr ys[i])) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_retry_intersection H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α old steps accesses bytes copy
  intro desc pre op post splitSteps i hi upper lower
  have storeOrder : ys.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have prefixOrder := storeOrder.sublist (List.take_sublist (i+1) ys)
  rw [List.take_succ_eq_append_getElem hi] at prefixOrder
  have mem (k) : (true,addr ys[i]) ∈ bytes.take k ↔ addr ys[i] ∈ (ys.take k).map addr :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old op.2 k (addr ys[i])).1
  have active : (true,addr ys[i]) ∈ bytes.take op.1 := by
    have ht : i < (ys.take op.1).length := by rw [List.length_take]; omega
    have here := List.getElem_mem ht
    rw [List.getElem_take] at here
    exact (mem _).mpr (List.mem_map.mpr ⟨_,here,rfl⟩)
  have misses (k) (le : k ≤ i) : (true,addr ys[i]) ∉ bytes.take k := by
    intro hitAddr
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp ((mem k).mp hitAddr)
    have early : r ∈ (ys.take i).take k := by rwa [List.take_take,Nat.min_eq_left le]
    have pos := ((List.pairwise_append.mp prefixOrder).2.2 r
      (List.mem_of_mem_take early) ys[i] List.mem_cons_self).1
    rw [eq,BitVec.sub_self] at pos
    contradiction
  have allSmall : ∀ w ∈ post, w.1 ≤ i := by
    rw [splitSteps] at desc
    have ord := (List.pairwise_cons.mp (List.pairwise_append.mp desc).2.1).2
    cases post with
    | nil => simp
    | cons b tail =>
      have le := lower b rfl
      intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · exact le
      · exact Nat.le_trans (Nat.le_of_lt ((List.pairwise_cons.mp ord).1 w ht)) le
  have skip (ops : List (Nat × (BitVec 64 → α))) (base : BitVec 64 → α)
      (small : ∀ w ∈ ops, w.1 ≤ i) : ops.foldl copy base (addr ys[i]) = base (addr ys[i]) := by
    induction ops generalizing base with
    | nil => rfl
    | cons w rest ih =>
      rw [List.foldl_cons,ih _ (fun q h => small q (List.mem_cons_of_mem _ h))]
      exact ite_eq_right (misses _ (small w List.mem_cons_self))
  rw [splitSteps,List.foldl_append,List.foldl_cons,skip post _ allSmall]
  exact ite_eq_left active

end IsaWitness.Chip.GB10
end
