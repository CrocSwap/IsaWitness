/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSummaryLength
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
theorem gb10_sve_mixed_summary_cut_witness {real : Type} [SailReal real]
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
        ∀ (α : Type) [DecidableEq α] (l r : α) (steps other : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let count := fun ops : List (Nat × (BitVec 64 → α)) =>
            min ((ops.map Prod.fst).foldr max 0) ys.length
          let runAt := fun (ops : List (Nat × (BitVec 64 → α))) (a : α) =>
            ops.foldl copy (fun _ => a)
          l ≠ r → count steps ≠ count other →
            ∃ (i : Nat) (hi : i < ys.length), i = min (count steps) (count other) ∧
              (runAt steps l (addr ys[i]) ≠ runAt other l (addr ys[i]) ∨
               runAt steps r (addr ys[i]) ≠ runAt other r (addr ys[i]))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_summary_length H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α inst l r steps other accesses bytes copy count runAt diff unequal
  let i := min (count steps) (count other)
  have hi : i < ys.length := by unfold i; unfold count at unequal ⊢; omega
  refine ⟨i,hi,rfl,?_⟩
  have order : ys.Pairwise (fun x y => 0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have test (ops : List (Nat × (BitVec 64 → α))) : runAt ops l (addr ys[i]) = runAt ops r (addr ys[i]) ↔ i < count ops := by
    let k := (ops.map Prod.fst).foldr max 0
    have hits : ys.filter (fun q => decide (runAt ops l (addr q) = runAt ops r (addr q))) =
        ys.take k := (law α l r ops diff).1
    change _ ↔ i < min k ys.length
    constructor
    · intro eq
      have mem : ys[i] ∈ ys.take k := by
        rw [← hits]
        exact List.mem_filter.mpr ⟨List.getElem_mem ..,decide_eq_true eq⟩
      obtain ⟨j,hj,same⟩ := List.mem_iff_getElem.mp mem
      rw [List.getElem_take] at same
      rw [List.length_take] at hj
      have jlen : j < ys.length := by omega
      by_cases ji : j < i
      · have lt : 0 < (addr ys[i] - addr ys[j]).toNat :=
          (List.pairwise_iff_getElem.mp order j i (by omega) hi ji).1
        rw [same,BitVec.sub_self] at lt
        contradiction
      · omega
    · intro lt
      have hj : i < (ys.take k).length := by rwa [List.length_take]
      have mem : ys[i] ∈ ys.take k := List.mem_iff_getElem.mpr ⟨i,hj,List.getElem_take⟩
      rw [← hits] at mem
      exact of_decide_eq_true (List.mem_filter.mp mem).2
  by_cases eq : runAt steps l (addr ys[i]) = runAt other l (addr ys[i])
  · right
    intro same
    have t := test steps
    rw [eq,same, test other] at t
    unfold i at t
    omega
  · exact Or.inl eq

end IsaWitness.Chip.GB10
end
