/- SPDX-License-Identifier: Apache-2.0 -/
module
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
open scoped List

private theorem ordered_subset {α : Type} {R : α → α → Prop}
    (asym : ∀ a b, R a b → R b a → False)
    {xs ys : List α} (left : xs.Pairwise R) (right : ys.Pairwise R)
    (incl : xs ⊆ ys) : xs <+ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a tail => exact False.elim (List.not_mem_nil (incl (List.mem_cons_self ..)))
  | cons b tail ih =>
    rw [List.pairwise_cons] at right
    by_cases hb : b ∈ xs
    · cases xs with
      | nil => contradiction
      | cons a rest =>
        rw [List.pairwise_cons] at left
        have eq : a = b := by
          rcases List.mem_cons.mp (incl (List.mem_cons_self ..)) with h | ha
          · exact h
          rcases List.mem_cons.mp hb with h | h
          · exact h.symm
          exact False.elim (asym a b (left.1 b h) (right.1 a ha))
        subst b
        apply List.Sublist.cons_cons
        refine ih left.2 right.2 ?_
        intro c hc
        rcases List.mem_cons.mp (incl (List.mem_cons_of_mem _ hc)) with rfl | h
        · exact False.elim (asym _ _ (left.1 _ hc) (left.1 _ hc))
        · exact h
    · apply List.Sublist.cons
      refine ih left right.2 ?_
      intro c hc
      rcases List.mem_cons.mp (incl hc) with rfl | h
      · exact False.elim (hb hc)
      · exact h

theorem gb10_sve_address_subset {real : Type} [SailReal real]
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
    let xs := (dataVATraceV3 (eventDelta s final)).map Prod.fst
    let ys := (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst
    xs ⊆ ys ↔ xs <+ ys := by
  intro xs ys
  refine ⟨fun incl => ?_,fun sub => sub.subset⟩
  let R := fun a b : Option Nat =>
    let d := (BitVec.ofNat 64 (b.getD 0) - BitVec.ofNat 64 (a.getD 0)).toNat
    0 < d ∧ d ≤ 15
  have left : xs.Pairwise R := List.pairwise_map.mpr
    (gb10_sve_trace_distance H matched host wb aligned view p hp hit ok)
  have right : ys.Pairwise R := List.pairwise_map.mpr
    (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂)
  refine ordered_subset ?_ left right incl
  intro a b ab ba
  let x := BitVec.ofNat 64 (a.getD 0)
  let y := BitVec.ofNat 64 (b.getD 0)
  have zero : (y - x) + (x - y) = 0#64 := by
    rw [BitVec.sub_eq_add_neg x y,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.add_neg_eq_sub,BitVec.sub_self]
  change 0 < (y - x).toNat ∧ (y - x).toNat ≤ 15 at ab
  change 0 < (x - y).toNat ∧ (x - y).toNat ≤ 15 at ba
  have sum := congrArg BitVec.toNat zero
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at sum
  change (y - x).toNat + (x - y).toNat = 0 at sum
  omega

end IsaWitness.Chip.GB10
end
