/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveOffsetIff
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
theorem gb10_sve_trace_set_iff {real : Type} [SailReal real]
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
    let left := dataVATraceV3 (eventDelta s final)
    let right := dataVATraceV3 (eventDelta s₂ final₂)
    left = right ↔ left.head? = right.head? ∧ (∀ a, a ∈ left.map Prod.fst ↔ a ∈ right.map Prod.fst) := by
  dsimp only
  constructor
  · intro eq; rw [eq]; simp
  rintro ⟨hd,same⟩
  cases left : dataVATraceV3 (eventDelta s final) with
  | nil =>
    rw [left] at hd
    cases right : dataVATraceV3 (eventDelta s₂ final₂) with
    | nil => rfl
    | cons b bs => rw [right] at hd; contradiction
  | cons first rest =>
    rw [left] at hd same
    cases right : dataVATraceV3 (eventDelta s₂ final₂) with
    | nil => rw [right] at hd; contradiction
    | cons b tail =>
      rw [right] at hd same
      have eq : first = b := Option.some.inj hd
      subst b
      apply congrArg (List.cons first)
      apply (gb10_sve_offset_iff H matched host wb aligned view p hp hit ok
        H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ first rest tail left right).mpr
      intro i hi
      let d := fun a : Option Nat =>
        (BitVec.ofNat 64 (a.getD 0) - BitVec.ofNat 64 (first.1.getD 0)).toNat
      have nonzero : i ≠ d first.1 := by
        obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hi
        unfold d
        rw [BitVec.sub_self]
        change 1 + 1 * j ≠ 0
        omega
      have transfer (xs ys : List (Option Nat × Nat × Bool))
          (incl : ∀ a, a ∈ (first :: xs).map Prod.fst → a ∈ (first :: ys).map Prod.fst)
          (mem : i ∈ xs.map (fun row => d row.1)) : i ∈ ys.map (fun row => d row.1) := by
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
        have seen := incl r.1 (List.mem_map.mpr ⟨r,List.mem_cons_of_mem _ hr,rfl⟩)
        rw [List.map_cons] at seen
        rcases List.mem_cons.mp seen with h | h
        · exact False.elim (nonzero (eq.symm.trans (congrArg d h)))
        obtain ⟨r',hr',e⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨r',hr',(congrArg d e).trans eq⟩
      exact ⟨transfer rest tail (fun a => (same a).mp), transfer tail rest (fun a => (same a).mpr)⟩

end IsaWitness.Chip.GB10
end
