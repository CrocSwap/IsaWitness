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
theorem gb10_sve_cross_holes {real : Type} [SailReal real]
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
      dist last + rows.length + holes.length = 16 ∧
      ((addr last).toNat / 4096 ≠ va.toNat / 4096 →
        va.toNat % 4096 + rows.length + holes.length + (4095 - (addr last).toNat % 4096) = 15) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  have decomp : rows = pre ++ [last] := split
  let dist := fun r => (va - addr r).toNat
  have lower : 0 < dist last ∧ dist last ≤ 15 :=
    near last (show last ∈ rows by rw [decomp]; simp)
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,?_⟩
  intro dist₂ candidates holes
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
  have incl : rows.map dist ⊆ List.range' (dist last) (16 - dist last) := by
    intro n mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have hi : dist r ≤ 15 := (near r hr).2
    have lo : dist last ≤ dist r := by
      rw [decomp] at hr
      rcases List.mem_append.mp hr with h | h
      · exact Nat.le_of_lt (closest r h)
      · simp [List.mem_singleton.mp h]
    rw [List.mem_range'_1]
    omega
  let used := candidates.filter (rows.map dist).contains
  have sub : used ⊆ rows.map dist := by
    intro i h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have rev : rows.map dist ⊆ used := by
    intro i h
    exact List.mem_filter.mpr ⟨incl h,List.contains_iff_mem.mpr h⟩
  have once : candidates.Nodup := List.nodup_range'
  have usedOnce : used.Nodup := once.sublist List.filter_sublist
  have size := Nat.le_antisymm (usedOnce.length_le_of_subset sub) (nd.length_le_of_subset rev)
  rw [List.length_map] at size
  have partition := List.length_eq_countP_add_countP (l := candidates) (rows.map dist).contains
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at partition
  change candidates.length = used.length + holes.length at partition
  have len : candidates.length = 16 - dist last := List.length_range'
  change dist last + rows.length + holes.length = 16 ∧ _
  have sum : dist last + rows.length + holes.length = 16 := by omega
  refine ⟨sum,?_⟩
  intro cross
  unfold dist at sum lower
  simp only [BitVec.toNat_sub] at sum lower
  omega

end IsaWitness.Chip.GB10
end
