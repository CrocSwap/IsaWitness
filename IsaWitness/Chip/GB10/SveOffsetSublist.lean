/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRelativeOrder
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
private theorem sorted_equal {xs ys : List Nat}
    (left : xs.Pairwise (· < ·)) (right : ys.Pairwise (· < ·))
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact False.elim (List.not_mem_nil ((same b).mpr (List.mem_cons_self ..)))
  | cons a tail ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((same a).mp (List.mem_cons_self ..)))
    | cons b bs =>
      rw [List.pairwise_cons] at left right
      have eq : a = b := by
        rcases List.mem_cons.mp ((same a).mp (List.mem_cons_self ..)) with h | ha
        · exact h
        rcases List.mem_cons.mp ((same b).mpr (List.mem_cons_self ..)) with h | hb
        · exact h.symm
        exact False.elim (Nat.lt_asymm (left.1 b hb) (right.1 a ha))
      subst b
      congr 1
      apply ih left.2 right.2
      intro i
      by_cases h : i = a
      · subst i
        exact iff_of_false (fun h => Nat.lt_irrefl _ (left.1 _ h)) (fun h => Nat.lt_irrefl _ (right.1 _ h))
      simpa only [List.mem_cons,h,false_or] using same i

theorem gb10_sve_offset_sublist {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let offsets := rest.map (fun row => (BitVec.ofNat 64 (row.1.getD 0) - start).toNat)
      offsets = (List.range' 1 15).filter (fun i => decide (i ∈ offsets)) := by
  intro first rest eq
  obtain ⟨bounds,sorted⟩ := gb10_sve_relative_order H matched host wb aligned view p hp hit ok first rest eq
  have ord : (List.range' 1 15).Pairwise (· < ·) := List.pairwise_lt_range' 1
  apply sorted_equal sorted (ord.filter _)
  intro i
  rw [List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
  have lim := bounds row hr
  let d := (BitVec.ofNat 64 (row.1.getD 0) - BitVec.ofNat 64 (first.1.getD 0)).toNat
  change 0 < d ∧ d ≤ 15 at lim
  change d ∈ List.range' 1 15
  apply List.mem_range'.mpr
  refine ⟨d - 1,?_,?_⟩ <;> omega

end IsaWitness.Chip.GB10
end
