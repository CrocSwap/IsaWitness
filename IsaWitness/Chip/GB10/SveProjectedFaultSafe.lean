/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasedFailure
public import IsaWitness.Chip.GB10.SveStoreNoRead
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
theorem gb10_sve_projected_fault_safe {real : Type} [SailReal real]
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
      let domain := some va.toNat :: rows.map Prod.fst
      (∀ a ∈ domain, ∀ b ∈ domain, project a = project b → a = b) →
      ∀ k, (true,target) ∉ bytes.take k ∧
        ∀ (left right peer : BitVec 64 → BitVec 8),
          let update := fun (mem : BitVec 64 → BitVec 8) a =>
            if (true,a) ∈ bytes.take k then peer a else mem a
          update left target = left target ∧ update right target = right target ∧
            (update left target ≠ update right target ↔ left target ≠ right target) := by
  intro above store rows positive
  obtain ⟨va,u,z,d,byte,call,miss,collision⟩ :=
    gb10_sve_aliased_failure H matched host wb aligned view p hp hit ok above store positive
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro project target accesses bytes domain inj k
  have safe : (true,target) ∉ bytes.take k := by
    intro mem
    obtain ⟨r,hr,ne,same⟩ := (collision project k).mp mem
    have within : r.1 ∈ domain :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,List.mem_of_mem_take hr,rfl⟩)
    exact ne (inj _ within _ (List.mem_cons_self ..) same)
  refine ⟨safe,?_⟩
  intro left right peer update
  simp only [update,ite_eq_right safe,and_self,iff_self]

end IsaWitness.Chip.GB10
end
