/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedMax
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_mixed_overlap_count {real : Type} [SailReal real]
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
    xs.length = 15 → ys.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (va = vb → ∀ m n : Nat,
        let reads := (xs.map addr).take m
        let stores := (ys.map addr).take n
        let common := (ys.map addr).take (min m n)
        common.Nodup ∧ common.length = min (min m n) 15 ∧
        (∀ a, a ∈ common ↔ a ∈ reads ∧ a ∈ stores) ∧
        ∀ overlap : List (BitVec 64), overlap.Nodup →
          (∀ a, a ∈ overlap ↔ a ∈ reads ∧ a ∈ stores) →
          overlap.length = min (min m n) 15) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,same⟩ :=
    gb10_sve_mixed_max H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore lx ly
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro eq m n reads stores common
  have rows : xs.map addr = ys.map addr := same.mp eq
  have unique : (ys.map addr).Nodup := by
    apply List.pairwise_map.mpr
    have order : ys.Pairwise (fun l r =>
        0 < (addr r - addr l).toNat ∧ (addr r - addr l).toNat ≤ 15) :=
      gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    refine order.imp ?_
    intro l r h sameAddr
    have lt := h.1
    rw [sameAddr,BitVec.sub_self] at lt
    contradiction
  have nd : common.Nodup := unique.sublist (List.take_sublist ..)
  have len : common.length = min (min m n) 15 := by simp [common,ly]
  have both (a) : a ∈ common ↔ a ∈ reads ∧ a ∈ stores := by
    unfold common reads stores
    rw [rows]
    by_cases le : m ≤ n
    · rw [Nat.min_eq_left le]
      exact ⟨fun h => ⟨h,(List.take_prefix_take_left le).subset h⟩,And.left⟩
    · have rev := Nat.le_of_not_ge le
      rw [Nat.min_eq_right rev]
      exact ⟨fun h => ⟨(List.take_prefix_take_left rev).subset h,h⟩,And.right⟩
  refine ⟨nd,len,both,?_⟩
  intro overlap free spec
  have sub : overlap ⊆ common := fun a h => (both a).mpr ((spec a).mp h)
  have rev : common ⊆ overlap := fun a h => (spec a).mpr ((both a).mp h)
  exact (Nat.le_antisymm (free.length_le_of_subset sub) (nd.length_le_of_subset rev)).trans len

end IsaWitness.Chip.GB10
end
