/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReadPrefixMem
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
open scoped List
theorem gb10_sve_peer_read_iff {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (k : Nat) (before written : BitVec 64 → BitVec 8)
      (peer : List (Bool × BitVec 64)) (n : Nat),
      let commit := fun (xs : List (Bool × BitVec 64)) (m : Nat) (va : BitVec 64) =>
        if (true,va) ∈ xs.take m then written va else before va
      let addresses := (bytes.take k).map Prod.snd
      let after := commit peer n
      addresses.map (commit bytes k) ≠ addresses.map after ↔
        ∃ va, (false,va) ∈ bytes.take k ∧ (true,va) ∈ peer.take n ∧ before va ≠ written va := by
  intro load project accesses bytes k before written peer n commit addresses after
  have idle : commit bytes k = before :=
    gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok load project k _ before written
  have readOnly (a : Bool × BitVec 64) (ha : a ∈ bytes.take k) : a.1 = false := by
    have hin : a ∈ bytes := List.mem_of_mem_take ha
    obtain ⟨access,hx,mem⟩ := List.mem_flatMap.mp hin
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨wr,key,allRows,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok
      (List.ne_nil_of_mem hr)
    obtain ⟨_,rfl⟩ := allRows row hr
    cases wr
    · rfl
    · exfalso
      rcases load with e | e <;> rw [e] at key <;> revert key <;> decide +kernel
  rw [idle]
  constructor
  · intro different
    apply Classical.byContradiction
    intro no
    apply different
    apply List.map_inj_left.mpr
    intro va hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have h : (false,a.2) ∈ bytes.take k := by rw [← readOnly a ha]; exact ha
    unfold after commit
    split
    · rename_i w
      exact Classical.byContradiction fun ne => no ⟨_,h,w,ne⟩
    · rfl
  · rintro ⟨va,hr,hw,diff⟩ eq
    have hitVa : va ∈ addresses := List.mem_map.mpr ⟨_,hr,rfl⟩
    have e := List.map_inj_left.mp eq va hitVa
    unfold after commit at e
    simp only [hw,ite_true] at e
    exact diff e

end IsaWitness.Chip.GB10
end
