/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveObsDeterminesMem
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
theorem gb10_sve_equal_cut_values {real : Type} [SailReal real]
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
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (project : Option Nat → BitVec 64)
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    (project₂ : Option Nat → BitVec 64)
    (cut₂ : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil₂ : ∀ n, cut₂ [] n = [])
    (zero₂ : ∀ wr va tail, cut₂ ((wr,va,1) :: tail) 0 = [])
    (step₂ : ∀ wr va tail n, cut₂ ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut₂ tail n)
    (n m : Nat) :
    let xs := (dataVATraceV3 (eventDelta s final)).map fun r => (r.2.2,project r.1,r.2.1)
    let ys := (dataVATraceV3 (eventDelta s₂ final₂)).map fun r => (r.2.2,project₂ r.1,r.2.1)
    let flat := fun zs : List (Bool × BitVec 64 × Nat) =>
      zs.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    flat (cut xs n) = flat (cut₂ ys m) →
      ∀ left right : BitVec 64 → BitVec 8,
      (∀ va, (true,va) ∈ flat (cut xs n) → left va = right va) →
      ∀ before : BitVec 64 → BitVec 8,
      (fun va => if (true,va) ∈ (flat xs).take n then left va else before va) =
      (fun va => if (true,va) ∈ (flat ys).take m then right va else before va) := by
  intro xs ys flat same left right agree before
  have copy := gb10_sve_obs_determines_mem H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    project cut nil zero step project₂ cut₂ nil₂ zero₂ step₂ n m same before right
  refine Eq.trans ?_ copy
  have observed : flat (cut xs n) = (flat xs).take n :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n).2.2
  rw [observed] at agree
  funext va
  change (if (true,va) ∈ (flat xs).take n then left va else before va) =
    (if (true,va) ∈ (flat xs).take n then right va else before va)
  by_cases written : (true,va) ∈ (flat xs).take n
  · simp only [written,ite_true,agree va written]
  · simp only [written,ite_false]

end IsaWitness.Chip.GB10
end
