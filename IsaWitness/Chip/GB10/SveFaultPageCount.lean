/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePageTail
public import IsaWitness.Chip.GB10.SvePageOrder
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
private theorem sve_completed_fit {rows : List (Option Nat × Nat × Bool)}
    (first fault : BitVec 64) (wr : Bool)
    (span : ∀ row ∈ rows, ∃ i : Nat, i < 16 ∧ row = (some (first + BitVec.ofNat 64 i).toNat,1,wr))
    (unique : (rows.map Prod.fst).Nodup)
    (near : ∀ row ∈ rows, let d := (fault - BitVec.ofNat 64 (row.1.getD 0)).toNat
                         0 < d ∧ d ≤ 15) :
    rows.length ≤ (fault - first).toNat := by
  have cover : rows.map Prod.fst ⊆ (List.range (fault - first).toNat).map
      (fun i => some (first + BitVec.ofNat 64 i).toNat) := by
    intro va mem
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
    have h := near row hr
    obtain ⟨i,lt,rfl⟩ := span row hr
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,rfl⟩
    simp only [Option.getD,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at h
    rw [BitVec.toNat_sub]
    have a := first.isLt
    have b := fault.isLt
    omega
  simpa only [List.length_map,List.length_range] using unique.length_le_of_subset cover

theorem gb10_sve_fault_page_count {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {head : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
    (eq : dataVATraceV3 (eventDelta s final) = head :: tail)
    (fault : BitVec 64)
    (near : ∀ row ∈ dataVATraceV3 (eventDelta s final),
      let d := (fault - BitVec.ofNat 64 (row.1.getD 0)).toNat
      0 < d ∧ d ≤ 15) :
    let start := head.1.getD 0
    let rows := dataVATraceV3 (eventDelta s final)
    rows.length ≤ (fault - BitVec.ofNat 64 start).toNat ∧
    (rows.filter fun row => row.1.getD 0 / 4096 == start / 4096).length ≤ 4096 - start % 4096 ∧
    ((∀ row ∈ rows, row.1.getD 0 / 4096 = start / 4096) →
      rows.length ≤ 4096 - start % 4096) := by
  intro start rows
  have fil := gb10_sve_page_tail H matched host wb aligned view p hp hit ok eq
  refine ⟨?_,fil,?_⟩
  · obtain ⟨first,wr,h,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok eq
    have hs : BitVec.ofNat 64 start = first := by
      unfold start
      rw [h]
      simp
    rw [hs]
    have unique := (gb10_sve_page_order H matched host wb aligned view p hp hit ok).2.1
    exact sve_completed_fit first fault wr span unique near
  · intro all
    have same : (rows.filter fun row => row.1.getD 0 / 4096 == start / 4096) = rows :=
      List.filter_eq_self.mpr fun row mem => beq_iff_eq.mpr (all row mem)
    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length same).symm) fil

end IsaWitness.Chip.GB10
end
