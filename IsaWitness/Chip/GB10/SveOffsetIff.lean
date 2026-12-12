/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReconstruct
public import IsaWitness.Chip.GB10.SveOffsetSublist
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
theorem gb10_sve_offset_iff {real : Type} [SailReal real]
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
    ∀ first rest rest₂, dataVATraceV3 (eventDelta s final) = first :: rest →
      dataVATraceV3 (eventDelta s₂ final₂) = first :: rest₂ →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let offset := fun row : Option Nat × Nat × Bool => (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
      rest = rest₂ ↔ ∀ i ∈ List.range' 1 15, i ∈ rest.map offset ↔ i ∈ rest₂.map offset := by
  intro first rest rest₂ left right
  dsimp only
  constructor
  · intro eq; rw [eq]; simp
  intro same
  have rec₁ := gb10_sve_reconstruct H matched host wb aligned view p hp hit ok first rest left
  have rec₂ := gb10_sve_reconstruct H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ first rest₂ right
  have sub₁ := gb10_sve_offset_sublist H matched host wb aligned view p hp hit ok first rest left
  have sub₂ := gb10_sve_offset_sublist H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ first rest₂ right
  refine rec₁.trans (Eq.trans ?_ rec₂.symm)
  apply congrArg (List.map _)
  refine sub₁.trans (Eq.trans ?_ sub₂.symm)
  apply List.filter_congr
  intro i hi
  exact decide_eq_decide.mpr (same i hi)

end IsaWitness.Chip.GB10
end
