/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAddressSubset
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
theorem gb10_sve_row_sublist {real : Type} [SailReal real]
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
    (left.head?.map (fun r => r.2.2) = right.head?.map (fun r => r.2.2)) →
    (left.map Prod.fst ⊆ right.map Prod.fst ↔ left.Sublist right) := by
  intro left right dir
  refine ⟨fun incl => ?_,fun sub => (sub.map Prod.fst).subset⟩
  have sub := (gb10_sve_address_subset H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).mp incl
  obtain ⟨a,wr,l⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨b,wr₂,r⟩ := gb10_sve_trace_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have restore (rows : List (Option Nat × Nat × Bool)) (base : BitVec 64) (flag : Bool)
      (span : rows.Sublist ((List.range' 0 16).map (fun i : Nat =>
        (some (base + BitVec.ofInt 64 i).toNat,1,flag)))) :
      (rows.map Prod.fst).map (fun va => (va,1,flag)) = rows := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id rows]
    apply List.map_congr_left
    intro row mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset mem)
    rfl
  by_cases nil : left = []
  · rw [nil]; exact List.nil_sublist _
  have same : wr = wr₂ := by
    change left.Sublist _ at l
    change right.Sublist _ at r
    cases el : left with
    | nil => exact False.elim (nil el)
    | cons x xs =>
      rw [el] at dir l
      cases er : right with
      | nil => rw [er] at dir; contradiction
      | cons y ys =>
        rw [er] at dir r
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp (l.subset List.mem_cons_self)
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp (r.subset List.mem_cons_self)
        exact Option.some.inj dir
  subst wr₂
  have lift := sub.map (fun va => (va,1,wr))
  rw [restore left a wr l,restore right b wr r] at lift
  exact lift

end IsaWitness.Chip.GB10
end
