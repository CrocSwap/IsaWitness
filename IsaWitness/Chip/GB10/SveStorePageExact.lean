/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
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
theorem gb10_sve_store_page_exact {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let same := rows.filter fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096)
      rows.length = 15 → same.length = min 15 (va.toNat % 4096) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,index⟩ :=
    gb10_sve_store_index H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro same full
  let dist := fun r => (va - addr r).toNat
  have unique : (rows.map dist).Nodup := by
    apply List.pairwise_map.mpr
    have order : rows.Pairwise (fun a b =>
        0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
      gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine order.imp ?_
    intro a b h eq
    have aa := (addr a).isLt
    have bb := (addr b).isLt
    have vv := va.isLt
    change (va - addr a).toNat = (va - addr b).toNat at eq
    simp only [BitVec.toNat_sub] at eq h
    omega
  have exactDist (i : Nat) (hi : i < rows.length) : dist rows[i] = 15 - i := by
    have bounds : rows.length - i ≤ dist rows[i] ∧ dist rows[i] + i ≤ 15 := index i hi
    omega
  have criterion (r) (hr : r ∈ rows) : r ∈ same ↔ dist r ≤ va.toNat % 4096 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have gap := exactDist i hi
    have ha := (addr rows[i]).isLt
    have hb := va.isLt
    unfold same
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right (List.getElem_mem hi)]
    simp only [dist,BitVec.toNat_sub] at gap ⊢
    omega
  let expected := List.range' 1 (min 15 (va.toNat % 4096))
  have nd : (same.map dist).Nodup :=
    ((show same.Sublist rows from List.filter_sublist).map dist).nodup unique
  have nd₂ : expected.Nodup := List.nodup_range'
  have incl : same.map dist ⊆ expected := by
    intro j hj
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hj
    have hr := (List.mem_filter.mp mem).1
    have bound := (criterion r hr).mp mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have eq := exactDist i hi
    unfold expected
    rw [List.mem_range'_1]
    omega
  have rev : expected ⊆ same.map dist := by
    intro j hj
    unfold expected at hj
    rw [List.mem_range'_1] at hj
    have hi : 15 - j < rows.length := by omega
    have eq := exactDist _ hi
    refine List.mem_map.mpr ⟨rows[15-j],(criterion _ (List.getElem_mem hi)).mpr ?_,?_⟩ <;> omega
  have eq := Nat.le_antisymm (nd.length_le_of_subset incl) (nd₂.length_le_of_subset rev)
  simpa only [expected,List.length_map,List.length_range'] using eq

end IsaWitness.Chip.GB10
end
