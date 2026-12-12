/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextVisible
public import IsaWitness.Chip.GB10.SveFaultVisible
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
theorem gb10_sve_wrap_visible {real : Type} [SailReal real]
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
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      final₂.regs.PSTATE.EL ≠ EL0 → n < (dataVATraceV3 (eventDelta s₂ final₂)).length →
      lost.length = 14 →
      ∃ (start : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
        (dataVATraceV3 (eventDelta s₂ final₂)).head? = some (some start.toNat,1,true) ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
        bytes₂.drop n = [(true,start + 14#64)] ∧
        (start + 14#64) + 1#64 = start + 15#64 ∧
        ((start + 15#64) - (start + 14#64)).toNat = 1 ∧
        ((start + 14#64).toNat = 2^64 - 1 ↔ start + 15#64 = 0) ∧
        ((true,start + 14#64) ∈ bytes.take m →
          after low (start + 14#64) ≠ after high (start + 14#64)) ∧
        ∀ k, (true,start + 15#64) ∈ bytes.take m →
          commit bytes₂ (prior low) peer k (start + 15#64) ≠
          commit bytes₂ (prior high) peer k (start + 15#64) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden above strict size
  obtain ⟨start,u,z,d,byte,headVA,call,lastRow,_,visible⟩ := gb10_sve_next_visible
    H matched host wb aligned view p hp hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    project m n before peer low high sep lost unique hidden above strict size
  obtain ⟨other,_,_,_,_,headOther,_,failed⟩ := gb10_sve_fault_visible
    H matched host wb aligned view p hp hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    project m n before peer low high sep lost unique hidden above strict size
  have eq : other = start := BitVec.eq_of_toNat_eq
    (Option.some.inj (Prod.mk.inj (Option.some.inj (headOther.symm.trans headVA))).1)
  subst other
  have step : (start + 14#64) + 1#64 = start + 15#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨start,u,z,d,byte,headVA,call,lastRow,step,?_,?_,visible,failed⟩
  · rw [← step,BitVec.add_comm (start + 14#64),BitVec.add_sub_cancel]
    rfl
  · rw [← step,← BitVec.toNat_inj,BitVec.toNat_add]
    have h := (start + 14#64).isLt
    change _ ↔ ((start + 14#64).toNat + 1) % 2^64 = 0
    have wrap (x : Nat) (lim : x < 2^64) : x = 2^64 - 1 ↔ (x + 1) % 2^64 = 0 := by omega
    exact wrap _ h

end IsaWitness.Chip.GB10
end
