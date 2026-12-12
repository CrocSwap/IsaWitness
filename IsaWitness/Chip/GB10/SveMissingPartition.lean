/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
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
theorem gb10_sve_missing_partition {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      let dist := fun r => (va - addr r).toNat
      let candidates := List.range' (dist last) (16 - dist last)
      let holes := candidates.filter fun i => !(rows.map dist).contains i
      let skipped := List.range' 1 (dist last - 1)
      let missing := (List.range' 1 15).filter fun i => !(rows.map dist).contains i
      missing = skipped ++ holes ∧
        (∀ i ∈ skipped, 0 < i ∧ i < dist last) ∧
        (∀ i ∈ holes, dist last < i ∧ i ≤ 15) ∧
        (∀ i, 0 < i → i ≤ 15 → (i ∉ rows.map dist ↔ i < dist last ∨ i ∈ holes)) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  change rows = pre ++ [last] at split
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro dist candidates holes skipped missing
  have lastMem : last ∈ rows := by rw [split]; simp
  have bound : 0 < dist last ∧ dist last ≤ 15 := near last lastMem
  have absent (i : Nat) (lt : i < dist last) : i ∉ rows.map dist := by
    intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [split] at hr
    rcases List.mem_append.mp hr with h | h
    · exact Nat.lt_asymm lt (closest r h)
    · rw [List.mem_singleton.mp h] at lt
      exact Nat.lt_irrefl _ lt
  have small (i) (hi : i ∈ skipped) : 0 < i ∧ i < dist last := by
    unfold skipped at hi
    rw [List.mem_range'_1] at hi
    omega
  have hole (i) : i ∈ holes ↔ dist last ≤ i ∧ i ≤ 15 ∧ i ∉ rows.map dist := by
    unfold holes candidates
    rw [List.mem_filter,List.mem_range'_1]
    have absentI : (!(rows.map dist).contains i) = true ↔ i ∉ rows.map dist := by simp
    rw [absentI]
    constructor
    · rintro ⟨⟨lo,hi⟩,miss⟩
      exact ⟨lo,by omega,miss⟩
    · rintro ⟨lo,hi,miss⟩
      exact ⟨⟨lo,by omega⟩,miss⟩
  refine ⟨?_,small,?_,?_⟩
  · have parts : skipped ++ candidates = List.range' 1 15 := by
      have eq := List.range'_append_1 (s := 1) (m := dist last - 1) (n := 16 - dist last)
      rw [show 1 + (dist last - 1) = dist last by omega,
          show dist last - 1 + (16 - dist last) = 15 by omega] at eq
      exact eq
    unfold missing
    rw [← parts,List.filter_append]
    have retainAll : skipped.filter (fun i => !(rows.map dist).contains i) = skipped := by
      apply List.filter_eq_self.mpr
      intro i hi
      simp [absent i (small i hi).2]
    rw [retainAll]
  · intro i hi
    obtain ⟨le,cap,unused⟩ := (hole i).mp hi
    exact ⟨Nat.lt_of_le_of_ne le (fun e => unused (List.mem_map.mpr ⟨last,lastMem,e⟩)),cap⟩
  · intro i _ cap
    rw [hole]
    exact ⟨fun h => (Nat.lt_or_ge i (dist last)).imp_right (fun ge => ⟨ge,cap,h⟩),
      fun h => h.elim (absent i) (fun a => a.2.2)⟩
end IsaWitness.Chip.GB10
end
