/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveOverlapDistance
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

theorem gb10_sve_disjoint_spans {real : Type} [SailReal real]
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
    (∀ a b, left.head? = some a → right.head? = some b →
      let x := BitVec.ofNat 64 (a.1.getD 0)
      let y := BitVec.ofNat 64 (b.1.getD 0)
      ∀ i j : Nat, i < 16 → j < 16 → x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j) →
    ∀ va : Nat, some va ∈ left.map Prod.fst → some va ∉ right.map Prod.fst := by
  intro left right disjoint va mem mem₂
  cases l : left with
  | nil => simp [l] at mem
  | cons a xs =>
    cases r : right with
    | nil => simp [r] at mem₂
    | cons b ys =>
      rw [l] at mem
      rw [r] at mem₂
      have apart := disjoint a b (by rw [l]; rfl) (by rw [r]; rfl)
      let x := BitVec.ofNat 64 (a.1.getD 0)
      let y := BitVec.ofNat 64 (b.1.getD 0)
      have overlap := gb10_sve_overlap_distance H matched host wb aligned view p hp hit ok
        H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ a xs b ys l r va mem mem₂
      change (x - y).toNat ≤ 15 ∨ (y - x).toNat ≤ 15 at overlap
      change ∀ i j : Nat, i < 16 → j < 16 → x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j at apart
      rcases overlap with h | h
      · apply apart 0 (x - y).toNat (by decide) (by omega)
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm y,BitVec.sub_add_cancel]
        exact BitVec.add_zero _
      · apply apart (y - x).toNat 0 (by omega) (by decide)
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm x,BitVec.sub_add_cancel]
        exact (BitVec.add_zero _).symm

end IsaWitness.Chip.GB10
end
