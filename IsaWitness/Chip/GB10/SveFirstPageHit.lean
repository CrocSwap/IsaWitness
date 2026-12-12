/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePageAlias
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
theorem gb10_sve_first_page_hit {real : Type} [SailReal real]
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
      ∀ first, rows.head? = some first →
      (page first.1 = va.toNat / 4096 ↔
        ∀ k, 0 < k → (true,BitVec.ofNat 64 (va.toNat / 4096)) ∈ bytes.take k) := by
  intro above store rows positive
  obtain ⟨va,u,z,d,byte,call,miss,law⟩ :=
    gb10_sve_page_alias H matched host wb aligned view p hp hit ok above store positive
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro page accesses bytes
  have hits (k : Nat) : (true,BitVec.ofNat 64 (va.toNat / 4096)) ∈ bytes.take k ↔
      ∃ r ∈ rows.take k, page r.1 = va.toNat / 4096 := law k
  intro first head
  have singleton : rows.take 1 = [first] := by
    cases e : rows with
    | nil => simp [e] at head
    | cons x xs =>
      rw [e,List.head?_cons] at head
      rw [Option.some.inj head]
      rfl
  constructor
  · intro same k hk
    apply (hits k).mpr
    refine ⟨first,?_,same⟩
    have sub : (rows.take k).take 1 = [first] := by
      rw [List.take_take,Nat.min_eq_left hk,singleton]
    exact List.mem_of_mem_take (show first ∈ (rows.take k).take 1 by rw [sub]; simp)
  intro allCuts
  obtain ⟨r,mem,eq⟩ := (hits 1).mp (allCuts 1 (by decide))
  rw [singleton,List.mem_singleton] at mem
  rwa [← mem]

end IsaWitness.Chip.GB10
end
