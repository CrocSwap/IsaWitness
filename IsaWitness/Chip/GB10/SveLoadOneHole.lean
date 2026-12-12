/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistUnique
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
theorem gb10_sve_load_one_hole {real : Type} [SailReal real]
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
    rows.length = 14 →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let dist := fun r => (va - addr r).toNat
      ∃ missing : Nat, 0 < missing ∧ missing ≤ 15 ∧ missing ∉ rows.map dist ∧
        ∀ i, 0 < i → i ≤ 15 → (i ∈ rows.map dist ↔ i ≠ missing) := by
  intro above pos isLoad rows addr size
  obtain ⟨va,u,z,d,call,nd,_,near⟩ :=
    gb10_sve_load_dist_unique H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,call,?_⟩
  intro dist
  let seen := rows.map dist
  let window := List.range' 1 15
  have len : seen.length = 14 := by simp [seen,size]
  have lim : window.length = 15 := by simp [window]
  have valid (i : Nat) : i ∈ window ↔ 0 < i ∧ i ≤ 15 := by
    unfold window
    rw [List.mem_range'_1]
    omega
  have sub : seen ⊆ window := by
    intro i h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact (valid _).mpr (near r hr)
  have existsHole : ∃ i ∈ window, i ∉ seen := by
    apply Classical.byContradiction
    intro none
    have incl : window ⊆ seen := fun i hi =>
      Classical.byContradiction (fun miss => none ⟨i,hi,miss⟩)
    have bad := (show window.Nodup from List.nodup_range').length_le_of_subset incl
    omega
  obtain ⟨i,hi,miss⟩ := existsHole
  obtain ⟨lo,high⟩ := (valid i).mp hi
  refine ⟨i,lo,high,miss,?_⟩
  intro j posJ leJ
  constructor
  · intro hj eq
    exact miss (eq ▸ hj)
  · intro diff
    apply Classical.byContradiction
    intro absent
    have unique : (j :: i :: seen).Nodup :=
      List.nodup_cons.mpr ⟨by simp [diff,show j ∉ seen from absent],List.nodup_cons.mpr ⟨miss,nd⟩⟩
    have incl : j :: i :: seen ⊆ window :=
      List.cons_subset.mpr ⟨(valid j).mpr ⟨posJ,leJ⟩,List.cons_subset.mpr ⟨hi,sub⟩⟩
    have bad := unique.length_le_of_subset incl
    rw [List.length_cons,List.length_cons] at bad
    omega

end IsaWitness.Chip.GB10
end
