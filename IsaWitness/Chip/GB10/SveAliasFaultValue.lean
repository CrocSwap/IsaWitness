/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasedFailure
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
theorem gb10_sve_alias_fault_value {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    rows ≠ [] →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ rows.map Prod.fst ∧
      ∀ project : Option Nat → BitVec 64,
      let target := project (some va.toNat)
      let accesses := rows.map fun r => (r.2.2,project r.1,r.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ (k : Nat) (old new : BitVec 64 → BitVec 8),
      let result := if (true,target) ∈ bytes.take k then new target else old target
      let collision := ∃ r ∈ rows.take k, r.1 ≠ some va.toNat ∧ project r.1 = target
      (result ≠ old target ↔ collision ∧ new target ≠ old target) ∧
      (result = new target ↔ collision ∨ new target = old target) := by
  intro above store rows positive
  obtain ⟨va,u,z,d,byte,call,absent,law⟩ :=
    gb10_sve_aliased_failure H matched host wb aligned view p hp hit ok above store positive
  refine ⟨va,u,z,d,byte,call,absent,?_⟩
  intro project target accesses bytes k old new result collision
  have iff : (true,target) ∈ bytes.take k ↔ collision := law project k
  by_cases hit : (true,target) ∈ bytes.take k
  · simp [result,hit,iff.mp hit]
  · have miss : ¬ collision := fun h => hit (iff.mpr h)
    simp [result,hit,miss,eq_comm]

end IsaWitness.Chip.GB10
end
