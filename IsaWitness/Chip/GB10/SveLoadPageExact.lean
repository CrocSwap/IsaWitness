/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexBoth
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
theorem gb10_sve_load_page_exact {real : Type} [SailReal real]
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
      (rows.length = 15 →
        let localRows := rows.filter (fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096))
        localRows = rows.drop (15 - va.toNat % 4096) ∧
        localRows.length = min 15 (va.toNat % 4096)) := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,call,bounds⟩ :=
    gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro full localRows
  let inPage := fun r => decide ((addr r).toNat / 4096 = va.toNat / 4096)
  let k := 15 - va.toNat % 4096
  have test (i : Nat) (hi : i < rows.length) : inPage rows[i] ↔ k ≤ i := by
    have pair : rows.length - i ≤ (va - addr rows[i]).toNat ∧
        (va - addr rows[i]).toNat + i ≤ 15 := bounds i hi
    have x := va.isLt
    have y := (addr rows[i]).isLt
    simp only [inPage,decide_eq_true_eq,k]
    simp only [BitVec.toNat_sub] at pair
    omega
  have left : (rows.take k).filter inPage = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take,test]
    rw [List.length_take] at hi
    omega
  have right : (rows.drop k).filter inPage = rows.drop k := by
    apply List.filter_eq_self.mpr
    intro r h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_drop,test]
    omega
  have eq : localRows = rows.drop k := by
    change rows.filter inPage = _
    exact (congrArg (List.filter inPage) (List.take_append_drop k rows).symm).trans (by rw [List.filter_append,left,right,List.nil_append])
  exact ⟨eq,by rw [eq,List.length_drop,full]; unfold k; omega⟩

end IsaWitness.Chip.GB10
end
