/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultInFullOrder
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_skipped_count {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    (dataVATraceV3 (eventDelta s₂ final₂)).length = 16 →
    (dataVATraceV3 (eventDelta s₂ final₂)).head?.map Prod.fst = some first.1 →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    let fullRows := (dataVATraceV3 (eventDelta s₂ final₂)).map addr
    ∃ (va : BitVec 64) (j : Nat), j < 16 ∧ fullRows[j]? = some va ∧
      let completed := (first :: rest).map addr
      let skipped := (fullRows.take j).filter fun v => !completed.contains v
      skipped.length + completed.length = j ∧ skipped.length = j - completed.length ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq full same addr fullRows
  obtain ⟨va,j,lt,atJ,prior,failed⟩ := gb10_sve_fault_in_full_order H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above first rest eq full same
  refine ⟨va,j,lt,atJ,?_⟩
  intro completed skipped
  have unique (rs : List (Option Nat × Nat × Bool))
      (inc : rs.Pairwise (fun a b => 0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15)) :
      (rs.map addr).Nodup := by
    apply List.pairwise_map.mpr
    refine inc.imp ?_
    intro x y h sameAddr
    have pos := h.1
    rw [sameAddr,BitVec.sub_self] at pos
    exact (Nat.lt_irrefl 0) pos
  have inc := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [eq] at inc
  have once : completed.Nodup := unique _ inc
  have allOnce : fullRows.Nodup := unique _
    (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂)
  let used := (fullRows.take j).filter completed.contains
  have only : used ⊆ completed := by
    intro v hv
    exact List.contains_iff_mem.mp (List.mem_filter.mp hv).2
  have sub : completed ⊆ used := by
    intro v hv
    refine List.mem_filter.mpr ⟨?_,List.contains_iff_mem.mpr hv⟩
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,h⟩ := prior row mem
    change fullRows[i]? = some (addr row) at h
    have seen : (fullRows.take j)[i]? = some (addr row) := by
      rw [List.getElem?_take,ite_eq_left hi,h]
    exact List.mem_of_getElem? seen
  have usedOnce : used.Nodup :=
    (allOnce.sublist (List.take_prefix j fullRows).sublist).sublist List.filter_sublist
  have n := Nat.le_antisymm (usedOnce.length_le_of_subset only) (once.length_le_of_subset sub)
  have partition := List.length_eq_countP_add_countP (l := fullRows.take j) completed.contains
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,List.length_take] at partition
  have size : fullRows.length = 16 := by unfold fullRows; rw [List.length_map,full]
  simp only [size,Nat.min_eq_left (Nat.le_of_lt lt),decide_not, Bool.decide_eq_true] at partition
  change j = used.length + skipped.length at partition
  exact ⟨by omega,by omega,failed⟩

end IsaWitness.Chip.GB10
end
