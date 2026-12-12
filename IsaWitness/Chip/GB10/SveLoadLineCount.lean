/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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
theorem gb10_sve_load_line_count {real : Type} [SailReal real]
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
      let same := rows.filter fun r => decide ((addr r).toNat / 64 = va.toNat / 64)
      same.length ≤ min 15 (va.toNat % 64) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  intro same
  let dist := fun r => (va - addr r).toNat
  have sub : same.Sublist rows := List.filter_sublist
  have unique : (same.map dist).Nodup := by
    apply List.pairwise_map.mpr
    exact (order.sublist sub).imp (fun h eq => Nat.ne_of_lt h (Eq.symm eq))
  have incl : same.map dist ⊆ List.range' 1 (min 15 (va.toNat % 64)) := by
    intro i hi
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hi
    have gap : 0 < dist r ∧ dist r ≤ 15 := near r (sub.subset mem)
    have eq : (addr r).toNat / 64 = va.toNat / 64 :=
      of_decide_eq_true (List.mem_filter.mp mem).2
    have a := va.isLt
    have b := (addr r).isLt
    rw [List.mem_range'_1]
    simp only [dist,BitVec.toNat_sub] at gap ⊢
    omega
  simpa only [List.length_map,List.length_range'] using unique.length_le_of_subset incl

end IsaWitness.Chip.GB10
end
