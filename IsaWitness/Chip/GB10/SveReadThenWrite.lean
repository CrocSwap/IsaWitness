/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDirection
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Separate the order property from disjointness of the byte sets. -/
theorem sve_read_then_write {xs ys : List (Option Nat × Nat × Bool)}
    (readRows : ∀ row ∈ xs, ∃ va, row = (some va,1,false))
    (writeRows : ∀ row ∈ ys, ∃ va, row = (some va,1,true)) :
    (xs ++ ys).Pairwise (fun a b => a.2.2 = true → b.2.2 = true) ∧
    ((∀ va, (some va,1,false) ∈ xs ++ ys → (some va,1,true) ∉ xs ++ ys) ↔
     (∀ va, some va ∈ xs.map Prod.fst → some va ∉ ys.map Prod.fst)) := by
  have x (row) (h : row ∈ xs) : row.2.2 = false := by
    obtain ⟨_,rfl⟩ := readRows _ h
    rfl
  have y (row) (h : row ∈ ys) : row.2.2 = true := by
    obtain ⟨_,rfl⟩ := writeRows _ h
    rfl
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,fun _ _ b hb _ => y b hb⟩
    · exact List.pairwise_of_forall_sublist fun {a b} sub h =>
        False.elim (Bool.false_ne_true ((x a (sub.subset List.mem_cons_self)).symm.trans h))
    · exact List.pairwise_of_forall_sublist fun {a b} sub _ =>
        y b (sub.subset (by simp))
  constructor
  · intro dis va hx hy
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,g⟩ := List.mem_map.mp hy
    obtain ⟨_,rfl⟩ := readRows _ ha
    obtain ⟨_,rfl⟩ := writeRows _ hb
    cases e
    cases g
    exact dis _ (List.mem_append_left _ ha) (List.mem_append_right _ hb)
  · intro dis va hr hw
    rcases List.mem_append.mp hr with r | r
    · rcases List.mem_append.mp hw with w | w
      · exact Bool.false_ne_true (x _ w).symm
      · exact dis va (List.mem_map.mpr ⟨_,r,rfl⟩) (List.mem_map.mpr ⟨_,w,rfl⟩)
    · exact Bool.false_ne_true (y _ r)

theorem gb10_sve_read_then_write {real : Type} [SailReal real]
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
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (load : p.key = ld1bBrKey ∨ p.key = ld1bBiKey)
    (store : p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) :
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    (xs ++ ys).Pairwise (fun a b => a.2.2 = true → b.2.2 = true) ∧
    ((∀ va, (some va,1,false) ∈ xs ++ ys → (some va,1,true) ∉ xs ++ ys) ↔
     (∀ va, some va ∈ xs.map Prod.fst → some va ∉ ys.map Prod.fst)) := by
  apply sve_read_then_write
  · intro row h
    obtain ⟨wr,key,allRows,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok
      (List.ne_nil_of_mem h)
    cases wr
    · exact allRows row h
    · exfalso
      rcases load with e | e <;> rw [e] at key <;> revert key <;> decide +kernel
  · intro row h
    obtain ⟨wr,key,allRows,_⟩ := gb10_sve_trace_direction H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      (List.ne_nil_of_mem h)
    cases wr
    · exfalso
      rcases store with e | e <;> rw [e] at key <;> revert key <;> decide +kernel
    · exact allRows row h

end IsaWitness.Chip.GB10
end
