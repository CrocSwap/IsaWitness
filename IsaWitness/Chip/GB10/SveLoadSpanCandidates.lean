/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_load_span_candidates {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ i j (hi : i < rows.length) (hj : j < rows.length), i ≤ j →
        let span := (addr rows[j] - addr rows[i]).toNat
        let offsets := List.range' 1 (15 - span)
        let candidates := offsets.map fun k => addr rows[j] + BitVec.ofNat 64 k
        va ∈ candidates ∧ candidates.Nodup ∧ candidates.length = 15 - span ∧
          ∀ v : BitVec 64, v ∈ candidates ↔
            (0 < (v - addr rows[i]).toNat ∧ (v - addr rows[i]).toNat ≤ 15) ∧
            (0 < (v - addr rows[j]).toNat ∧ (v - addr rows[j]).toNat ≤ 15) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,_,near⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  have order : rows.Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  intro i j hi hj le span offsets candidates
  let x := addr rows[j]
  let y := addr rows[i]
  have small : (x - y).toNat ≤ 15 := by
    by_cases eq : i = j
    · subst j
      simp [x,y]
    exact (List.pairwise_iff_getElem.mp order i j hi hj (by omega)).2
  have range (k : Nat) : k ∈ offsets ↔ 0 < k ∧ k + (x - y).toNat ≤ 15 := by
    change k ∈ List.range' 1 (15 - (x - y).toNat) ↔ _
    rw [List.mem_range'_1]
    omega
  have inv (j : Nat) (hj : j ∈ offsets) : (x + BitVec.ofNat 64 j - x).toNat = j := by
    have cap := (range j).mp hj
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have spec (v : BitVec 64) : v ∈ candidates ↔
      (0 < (v - y).toNat ∧ (v - y).toNat ≤ 15) ∧
      (0 < (v - x).toNat ∧ (v - x).toNat ≤ 15) := by
    have equivalence : (v - x).toNat ∈ offsets ↔
        (0 < (v - y).toNat ∧ (v - y).toNat ≤ 15) ∧
        (0 < (v - x).toNat ∧ (v - x).toNat ≤ 15) := by
      rw [range]
      have a := x.isLt
      have b := y.isLt
      have c := v.isLt
      simp only [BitVec.toNat_sub] at small ⊢
      omega
    rw [← equivalence]
    constructor
    · intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      change x + BitVec.ofNat 64 j = v at eq
      rwa [← eq,inv j hj]
    intro mem
    refine List.mem_map.mpr ⟨_,mem,?_⟩
    change x + BitVec.ofNat 64 (v - x).toNat = v
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]
  refine ⟨(spec va).mpr ⟨near _ (List.getElem_mem hi),near _ (List.getElem_mem hj)⟩,?_,?_,spec⟩
  · apply List.pairwise_map.mpr
    have nd : offsets.Nodup := List.nodup_range'
    refine List.Pairwise.imp_of_mem ?_ nd
    intro j k hj hk ne eq
    change x + BitVec.ofNat 64 j = x + BitVec.ofNat 64 k at eq
    exact ne ((inv j hj).symm.trans ((congrArg (fun v => (v - x).toNat) eq).trans (inv k hk)))
  · unfold candidates offsets
    rw [List.length_map,List.length_range']

end IsaWitness.Chip.GB10
end
