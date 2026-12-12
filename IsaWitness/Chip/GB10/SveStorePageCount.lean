/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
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
theorem gb10_sve_store_page_count {real : Type} [SailReal real]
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
      let dist := fun r => (va - addr r).toNat
      let same := rows.filter fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096)
      same.length ≤ va.toNat % 4096 ∧
        ∀ r ∈ same, 0 < dist r ∧ dist r ≤ va.toNat % 4096 := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,_,_,call,_,near,_⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro dist same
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
  have bounds (r) (h : r ∈ same) : 0 < dist r ∧ dist r ≤ va.toNat % 4096 := by
    obtain ⟨mem,hit⟩ := List.mem_filter.mp h
    have eq : (addr r).toNat / 4096 = va.toNat / 4096 := of_decide_eq_true hit
    have gap : 0 < dist r ∧ dist r ≤ 15 := near r mem
    have ha := (addr r).isLt
    have hb := va.isLt
    simp only [dist,BitVec.toNat_sub] at gap ⊢
    omega
  refine ⟨?_,bounds⟩
  have nd : (same.map dist).Nodup :=
    ((show same.Sublist rows from List.filter_sublist).map dist).nodup unique
  have incl : same.map dist ⊆ List.range' 1 (va.toNat % 4096) := by
    intro i h
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    have := bounds r mem
    rw [List.mem_range'_1]
    omega
  have count := nd.length_le_of_subset incl
  rw [List.length_map,List.length_range'] at count
  exact count

end IsaWitness.Chip.GB10
end
