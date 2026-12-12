/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePairCount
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
theorem gb10_sve_retry_counts {real : Type} [SailReal real]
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
    let original := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    (original.length ≤ retry.length → retry.take original.length = original) →
    original.length < retry.length →
    ∀ va : Nat, ((original ++ retry).map Prod.fst).count (some va) =
      if some va ∈ original.map Prod.fst then 2
      else if some va ∈ retry.map Prod.fst then 1 else 0 := by
  intro original retry matchedPrefix longer va
  have pre : original <+: retry := List.prefix_iff_eq_take.mpr (matchedPrefix (Nat.le_of_lt longer)).symm
  have sub : original.map Prod.fst ⊆ retry.map Prod.fst := (pre.map _).subset
  obtain ⟨bound,twice,zero⟩ := gb10_sve_pair_count H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ va
  rw [List.map_append]
  split
  · rename_i h
    exact twice.mpr ⟨h,sub h⟩
  · rename_i missing
    split
    · rename_i newVA
      have nz := mt zero.mp (fun h => h.2 newVA)
      have nt := mt twice.mp (fun h => missing h.1)
      exact (show ∀ n : Nat, n ≤ 2 → n ≠ 0 → n ≠ 2 → n = 1 from by omega) _ bound nz nt
    · rename_i neither
      exact zero.mpr ⟨missing,neither⟩

end IsaWitness.Chip.GB10
end
