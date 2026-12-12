/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadAfterStore
public import IsaWitness.Chip.GB10.SvePrefixAgree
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

theorem gb10_sve_span_commute {real : Type} [SailReal real]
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
    let project := fun v : Option Nat => BitVec.ofNat 64 (v.getD 0)
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (before newMem newMem₂ : BitVec 64 → BitVec 8) (m n : Nat),
      commit (bytes right) (commit (bytes left) before newMem m) newMem₂ n =
        commit (bytes left) (commit (bytes right) before newMem₂ n) newMem m := by
  intro left right apart project bytes commit before newMem newMem₂ m n
  have safe := (gb10_sve_load_after_store H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ apart).1
  exact (gb10_sve_prefix_agree H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project before newMem newMem₂ m n
    (fun va l r => False.elim (safe va true true (List.mem_of_mem_take l) (List.mem_of_mem_take r)))).1

end IsaWitness.Chip.GB10
end
