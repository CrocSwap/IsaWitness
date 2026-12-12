/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSetIff
public import IsaWitness.Chip.GB10.SveTraceDistance
public import IsaWitness.Chip.GB10.SveTraceSpan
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
private theorem first_eq (x y : BitVec 64) (xy : (y - x).toNat ≤ 15)
    (yx : (x - y).toNat ≤ 15) : x = y := by
  have zero : (y - x) + (x - y) = 0#64 := by
    rw [BitVec.sub_eq_add_neg x y,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.add_neg_eq_sub,BitVec.sub_self]
  have n := congrArg BitVec.toNat zero
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at n
  change (y - x).toNat + (x - y).toNat = 0 at n
  have diff : (y - x).toNat = 0 := by omega
  have eq : y - x = 0#64 := BitVec.eq_of_toNat_eq diff
  have h := BitVec.sub_add_cancel y x
  rw [eq,BitVec.zero_add] at h
  exact h

private theorem head_bound {a : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
    (ordered : (a :: tail).Pairwise (fun u v =>
      let d := (BitVec.ofNat 64 (v.1.getD 0) - BitVec.ofNat 64 (u.1.getD 0)).toNat
      0 < d ∧ d ≤ 15)) {b : Option Nat} (seen : b ∈ (a :: tail).map Prod.fst) :
    (BitVec.ofNat 64 (b.getD 0) - BitVec.ofNat 64 (a.1.getD 0)).toNat ≤ 15 := by
  rw [List.map_cons] at seen
  rcases List.mem_cons.mp seen with rfl | mem
  · rw [BitVec.sub_self]; decide
  obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
  exact ((List.pairwise_cons.mp ordered).1 row h).2

theorem gb10_sve_trace_ext {real : Type} [SailReal real]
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
    left = right ↔ left.head?.map (fun a => a.2.2) = right.head?.map (fun a => a.2.2) ∧
      (∀ a, a ∈ left.map Prod.fst ↔ a ∈ right.map Prod.fst) := by
  dsimp only
  constructor
  · intro eq; rw [eq]; simp
  rintro ⟨dir,same⟩
  apply (gb10_sve_trace_set_iff H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).mpr
  refine ⟨?_,same⟩
  have ord := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  have ord₂ := gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  obtain ⟨x,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨y,wr₂,sub₂⟩ := gb10_sve_trace_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  cases l : dataVATraceV3 (eventDelta s final) <;>
    cases r : dataVATraceV3 (eventDelta s₂ final₂) <;> rw [l,r] at dir
  · contradiction
  · contradiction
  rename_i a xs b ys
  rw [l] at ord sub
  rw [r] at ord₂ sub₂
  rw [l,r] at same
  have ab := head_bound ord ((same b.1).mpr (by simp))
  have ba := head_bound ord₂ ((same a.1).mp (by simp))
  have eq := first_eq _ _ ab ba
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_cons_self ..))
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub₂.subset (List.mem_cons_self ..))
  simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  have dw : wr = wr₂ := Option.some.inj dir
  simp only [List.head?_cons,eq,dw]

end IsaWitness.Chip.GB10
end
