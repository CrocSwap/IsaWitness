/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
import all IsaWitness.Chip.GB10.SveMaxPendingUnique
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_load_full_window {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let rows := dataVATraceV3 (eventDelta s final)
      let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
      let dist := fun r => (va - addr r).toNat
      rows.length = 15 → (rows.map dist).Perm (List.range' 1 15) ∧
        ∀ i : Nat, 1 ≤ i → i ≤ 15 → ∃ r ∈ rows, dist r = i := by
  intro above pos load
  obtain ⟨va,u,z,d,call,_,near⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro rows addr dist full
  have nd : (rows.map dist).Nodup := by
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
  have inc : rows.map dist ⊆ List.range' 1 15 := by
    intro n mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have h : 0 < dist r ∧ dist r ≤ 15 := near r hr
    rw [List.mem_range'_1]
    omega
  have perm := perm_of_cover nd inc (by rw [List.length_map,List.length_range',full])
  refine ⟨perm,?_⟩
  intro i lo hi
  apply List.mem_map.mp
  rw [perm.mem_iff,List.mem_range'_1]
  omega

end IsaWitness.Chip.GB10
end
