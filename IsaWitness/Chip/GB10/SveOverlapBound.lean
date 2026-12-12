/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFirstSpan
public import IsaWitness.Chip.GB10.SveCycleUnique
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
theorem gb10_sve_overlap_bound {real : Type} [SailReal real]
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
    ∀ first rest first₂ rest₂, dataVATraceV3 (eventDelta s final) = first :: rest →
      dataVATraceV3 (eventDelta s₂ final₂) = first₂ :: rest₂ →
      let x := BitVec.ofNat 64 (first.1.getD 0)
      let y := BitVec.ofNat 64 (first₂.1.getD 0)
      let xs := (dataVATraceV3 (eventDelta s final)).map Prod.fst
      let ys := (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst
      (xs.filter (fun a => decide (a ∈ ys))).length ≤
        16 - min (x - y).toNat (y - x).toNat := by
  intro first rest first₂ rest₂ left right
  obtain ⟨x,wr,rfl,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok left
  obtain ⟨y,wr₂,rfl,span₂⟩ := gb10_sve_first_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ right
  simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  let xs := (dataVATraceV3 (eventDelta s final)).map Prod.fst
  let ys := (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst
  let shared := xs.filter (fun a => decide (a ∈ ys))
  have uniq : shared.Nodup := List.filter_sublist.nodup
    (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
  have both (v : Option Nat) (mem : v ∈ shared) :
      ∃ i j : Nat, i < 16 ∧ j < 16 ∧ v = some (x + BitVec.ofNat 64 i).toNat ∧
        v = some (y + BitVec.ofNat 64 j).toNat := by
    obtain ⟨a,b⟩ := List.mem_filter.mp mem
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp a
    obtain ⟨q,g,e⟩ := List.mem_map.mp (of_decide_eq_true b)
    obtain ⟨i,hi,rfl⟩ := span r h
    obtain ⟨j,hj,rfl⟩ := span₂ q g
    exact ⟨i,j,hi,hj,rfl,e.symm⟩
  have bound (a b : BitVec 64) (le : (a-b).toNat ≤ (b-a).toNat)
      (seen : ∀ v ∈ shared, ∃ i j : Nat, i < 16 ∧ j < 16 ∧ v = some (a + BitVec.ofNat 64 i).toNat ∧
        v = some (b + BitVec.ofNat 64 j).toNat) :
      shared.length ≤ 16 - (a-b).toNat := by
    have sub : shared ⊆ (List.range (16 - (a-b).toNat)).map (fun i => some (a + BitVec.ofNat 64 i).toNat) := by
      intro v mem
      obtain ⟨i,j,hi,hj,rfl,e⟩ := seen v mem
      refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,rfl⟩
      have h := Option.some.inj e
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at h
      rw [BitVec.toNat_sub,BitVec.toNat_sub] at le
      rw [BitVec.toNat_sub]
      have ha := a.isLt
      have hb := b.isLt
      omega
    simpa only [List.length_map,List.length_range] using uniq.length_le_of_subset sub
  rcases Nat.le_total (x-y).toNat (y-x).toNat with h | h
  · rw [Nat.min_eq_left h]
    exact bound x y h both
  · rw [Nat.min_eq_right h]
    apply bound y x h
    intro v mem
    obtain ⟨i,j,hi,hj,a,b⟩ := both v mem
    exact ⟨j,i,hj,hi,b,a⟩

end IsaWitness.Chip.GB10
end
