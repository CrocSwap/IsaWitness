/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFailedByteOld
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
theorem gb10_sve_aliased_failure {real : Type} [SailReal real]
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
      ∀ k, (true,target) ∈ bytes.take k ↔
        ∃ r ∈ rows.take k, r.1 ≠ some va.toNat ∧ project r.1 = target := by
  intro above store rows positive
  rcases gb10_sve_failed_byte_old H matched host wb aligned view p hp hit ok above store with
    empty | ⟨va,_,_,_,z,u,d,byte,_,_,call,miss,_⟩
  · exact False.elim (positive empty.1)
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro project target accesses bytes k
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  rw [flat,← List.map_take]
  constructor
  · intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    exact ⟨r,hr,fun h => miss (List.mem_map.mpr ⟨r,List.take_subset k rows hr,h⟩),congrArg Prod.snd eq⟩
  · rintro ⟨r,hr,_,eq⟩
    refine List.mem_map.mpr ⟨r,hr,Prod.ext ?_ eq⟩
    obtain ⟨a,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store r
      (List.take_subset k rows hr)
    rfl

end IsaWitness.Chip.GB10
end
