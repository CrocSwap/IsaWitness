/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveReadPrefixMem
public import IsaWitness.Chip.GB10.SveByteCut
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
theorem gb10_sve_probe_direction {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    :
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (k : Nat) (before low high : BitVec 64 → BitVec 8),
      0 < k → k < bytes.length → (∀ va, low va ≠ high va) →
      let copy := fun (payload : BitVec 64 → BitVec 8) va =>
        if (true,va) ∈ bytes.take k then payload va else before va
      ((p.key = st1bBrKey ∨ p.key = st1bBiKey) ↔ ∃ va, copy low va ≠ copy high va) ∧
      ((p.key = ld1bBrKey ∨ p.key = ld1bBiKey) ↔ copy low = copy high) := by
  intro project rows accesses bytes k before low high pos strict apart copy
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have len : k < rows.length := by rwa [flat,List.length_map] at strict
  have load (key : p.key = ld1bBrKey ∨ p.key = ld1bBiKey) : copy low = copy high := by
    have idle (payload) : copy payload = before :=
      gb10_sve_read_prefix_mem H matched host wb aligned view p hp hit ok key project k _ before payload
    exact (idle low).trans (idle high).symm
  have store (key : p.key = st1bBrKey ∨ p.key = st1bBiKey) : ∃ va, copy low va ≠ copy high va := by
    obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil (rows.take k)
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
    obtain ⟨va,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok key r
      (List.mem_of_mem_take h)
    have mem : (true,project (some va)) ∈ bytes.take k := by
      rw [flat,← List.map_take]
      exact List.mem_map.mpr ⟨_,h,rfl⟩
    exact ⟨project (some va),by simp [copy,mem,apart]⟩
  obtain ⟨wr,key,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok
    (List.ne_nil_of_length_pos (Nat.lt_trans pos len))
  refine ⟨⟨store,?_⟩,⟨load,?_⟩⟩
  · rintro ⟨va,diff⟩
    cases wr
    · exact (diff (congrFun (load key) va)).elim
    · exact key
  · intro eq
    cases wr
    · exact key
    · obtain ⟨va,diff⟩ := store key
      exact (diff (congrFun eq va)).elim
end IsaWitness.Chip.GB10
end
