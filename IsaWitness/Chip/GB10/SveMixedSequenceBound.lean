/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceNormalize
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_sequence_bound {real : Type} [SailReal real]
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
        ∀ (α : Type) (steps : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let cap := fun op : Nat × (BitVec 64 → α) => (min op.1 ys.length, op.2)
          ∃ reduced : List (Nat × (BitVec 64 → α)),
            reduced.Sublist (steps.map cap) ∧ (∀ a ∈ reduced, 0 < a.1 ∧ a.1 ≤ ys.length) ∧
            reduced.Pairwise (fun a b => b.1 < a.1) ∧
            reduced.length ≤ ys.length ∧ ∀ old, steps.foldl copy old = reduced.foldl copy old) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_normalize H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α steps accesses bytes copy
  intro cap
  obtain ⟨reduced,sub,pos,order,same⟩ := law α (steps.map cap)
  have bounds (op) (h : op ∈ reduced) : 0 < op.1 ∧ op.1 ≤ ys.length := by
    refine ⟨pos op h,?_⟩
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (sub.subset h)
    exact Nat.min_le_right _ _
  refine ⟨reduced,sub,bounds,order,?_,?_⟩
  · have unique : (reduced.map Prod.fst).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact order.imp fun h => Nat.ne_of_gt h
    have incl : reduced.map Prod.fst ⊆ List.range' 1 ys.length := by
      intro i hi
      obtain ⟨op,h,rfl⟩ := List.mem_map.mp hi
      have bound := bounds op h
      rw [List.mem_range'_1]
      omega
    simpa using unique.length_le_of_subset incl
  · have one (old : BitVec 64 → α) (op) : copy old op = copy old (cap op) := by
      funext x
      have mem (k) : (true,x) ∈ bytes.take k ↔ x ∈ (ys.take k).map addr :=
        (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
          isStore (fun key => BitVec.ofNat 64 (key.getD 0)) old op.2 k x).1
      have short : ys.take (min op.1 ys.length) = ys.take op.1 := by
        rw [← List.take_take,List.take_length]
      simp only [copy,cap,mem,short]
    have allCaps (ops : List (Nat × (BitVec 64 → α))) (old) :
        ops.foldl copy old = (ops.map cap).foldl copy old := by
      induction ops generalizing old with
      | nil => rfl
      | cons op rest ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,one old op,ih]
    intro old
    exact (allCaps steps old).trans (same old)

end IsaWitness.Chip.GB10
end
