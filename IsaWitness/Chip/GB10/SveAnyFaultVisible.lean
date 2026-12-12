/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFailedByteOld
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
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
theorem gb10_sve_any_fault_visible {real : Type} [SailReal real]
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
    ∀ project : Option Nat → BitVec 64,
    let project₂ := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project₂ row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    final₂.regs.PSTATE.EL ≠ EL0 → (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    dataVATraceV3 (eventDelta s₂ final₂) ≠ [] →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst ∧
      ∀ (before peer low high : BitVec 64 → BitVec 8) (m n : Nat),
        (commit bytes₂ (commit bytes before low m) peer n va ≠
         commit bytes₂ (commit bytes before high m) peer n va ↔
          (true,va) ∈ bytes.take m ∧ low va ≠ high va) ∧
        ((true,va) ∈ bytes.take m → (false,va) ∉ bytes) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit above store positive
  rcases gb10_sve_failed_byte_old H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above store with
    empty | ⟨va,_,_,_,z,u,d,byte,_,_,call,miss,old⟩
  · exact False.elim (positive empty.1)
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro before peer low high m n
  have stays (value) : commit bytes₂ (commit bytes before value m) peer n va =
      commit bytes before value m va := old _ _ _
  rw [stays,stays]
  constructor
  · by_cases seen : (true,va) ∈ bytes.take m <;> simp [commit,seen]
  · intro seen read
    exact gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va read
      (List.take_subset m bytes seen)

end IsaWitness.Chip.GB10
end
