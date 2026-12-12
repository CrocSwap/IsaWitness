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
theorem gb10_sve_page_alias {real : Type} [SailReal real]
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
      let page := fun a : Option Nat => (BitVec.ofNat 64 (a.getD 0)).toNat / 4096
      let accesses := rows.map fun r => (r.2.2,BitVec.ofNat 64 (page r.1),r.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ k, (true,BitVec.ofNat 64 (va.toNat / 4096)) ∈ bytes.take k ↔
        ∃ r ∈ rows.take k, page r.1 = va.toNat / 4096 := by
  intro above store rows positive
  obtain ⟨va,u,z,d,byte,call,miss,law⟩ :=
    gb10_sve_aliased_failure H matched host wb aligned view p hp hit ok above store positive
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro page accesses bytes k
  let project := fun a => BitVec.ofNat 64 (page a)
  have target : project (some va.toNat) = BitVec.ofNat 64 (va.toNat / 4096) := by
    change BitVec.ofNat 64 ((BitVec.ofNat 64 va.toNat).toNat / 4096) = _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [← target]
  refine (law project k).trans ?_
  constructor
  · rintro ⟨r,hr,_,eq⟩
    refine ⟨r,hr,?_⟩
    rw [target] at eq
    have same := congrArg BitVec.toNat eq
    have small : page r.1 < 2^64 := by unfold page; omega
    have small₂ : va.toNat / 4096 < 2^64 := by omega
    simpa only [project,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small₂] using same
  · rintro ⟨r,hr,eq⟩
    refine ⟨r,hr,fun h => miss (List.mem_map.mpr ⟨r,List.take_subset k rows hr,h⟩),?_⟩
    rw [target]
    exact congrArg (BitVec.ofNat 64) eq

end IsaWitness.Chip.GB10
end
