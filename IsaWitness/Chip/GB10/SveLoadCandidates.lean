/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexBoth
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
theorem gb10_sve_load_candidates {real : Type} [SailReal real]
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
      ∀ i (h : i < rows.length),
        let offsets := List.range' (rows.length - i) (16 - rows.length)
        let candidates := offsets.map fun j => addr rows[i] + BitVec.ofNat 64 j
        va ∈ candidates ∧ candidates.Nodup ∧ candidates.length = 16 - rows.length ∧
          ∀ v : BitVec 64, v ∈ candidates ↔
            rows.length - i ≤ (v - addr rows[i]).toNat ∧ (v - addr rows[i]).toNat + i ≤ 15 := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,index⟩ :=
    gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  intro i h offsets candidates
  let x := addr rows[i]
  have bounds : rows.length - i ≤ (va - x).toNat ∧ (va - x).toNat + i ≤ 15 := index i h
  have range (j : Nat) : j ∈ offsets ↔ rows.length - i ≤ j ∧ j + i ≤ 15 := by
    unfold offsets
    rw [List.mem_range'_1]
    omega
  have inv (j : Nat) (hj : j ∈ offsets) : (x + BitVec.ofNat 64 j - x).toNat = j := by
    have cap := (range j).mp hj
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have spec (v : BitVec 64) : v ∈ candidates ↔
      rows.length - i ≤ (v - x).toNat ∧ (v - x).toNat + i ≤ 15 := by
    rw [← range]
    constructor
    · intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      change x + BitVec.ofNat 64 j = v at eq
      rwa [← eq,inv j hj]
    intro mem
    refine List.mem_map.mpr ⟨_,mem,?_⟩
    change x + BitVec.ofNat 64 (v - x).toNat = v
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]
  refine ⟨(spec va).mpr bounds,?_,?_,spec⟩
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
