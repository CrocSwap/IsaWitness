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
private theorem fill_range (xs : List Nat) (lo : Nat)
    (sorted : xs.Pairwise (· < ·))
    (bounds : ∀ i ∈ xs, lo ≤ i ∧ i < 4096)
    (tight : lo + xs.length = 4096) : xs = List.range' lo xs.length := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨larger,ordered⟩ := List.pairwise_cons.mp sorted
    have aLow := (bounds a List.mem_cons_self).1
    have aHigh := (bounds a List.mem_cons_self).2
    rw [List.length_cons] at tight
    have sub : xs ⊆ List.range' (a+1) (4096-(a+1)) := by
      intro i hi
      have u := (bounds i (List.mem_cons_of_mem _ hi)).2
      have l := larger i hi
      rw [List.mem_range'_1]
      omega
    have size := List.Nodup.length_le_of_subset (ordered.imp fun h => Nat.ne_of_lt h) sub
    rw [List.length_range'] at size
    have eq : a = lo := by omega
    subst a
    rw [List.length_cons,List.range'_succ]
    exact congrArg (List.cons lo) (ih (lo+1) ordered
      (fun i hi => ⟨larger i hi,(bounds i (List.mem_cons_of_mem _ hi)).2⟩) (by omega))

theorem gb10_sve_dense_suffix {real : Type} [SailReal real]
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
      ((addr last).toNat / 4096 ≠ va.toNat / 4096 →
       rows.length = 15 - va.toNat % 4096 →
        (∀ r ∈ rows, ((addr r).toNat / 4096 + 1) % 2^52 = va.toNat / 4096) ∧
        rows.map (fun r => (addr r).toNat % 4096) = List.range' (4096 - rows.length) rows.length) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro crossing maximum
  change 0 < rows.length at pos
  have info (r) (mem : r ∈ rows) :
      ((addr r).toNat / 4096 + 1) % 2^52 = va.toNat / 4096 ∧
      4096 - rows.length ≤ (addr r).toNat % 4096 := by
    have bound : (va - addr r).toNat ≤ 15 := (near r mem).2
    have order : (va - addr last).toNat ≤ (va - addr r).toNat := by
      have decomp : rows = pre ++ [last] := split
      rw [decomp] at mem
      rcases List.mem_append.mp mem with h | h
      · exact Nat.le_of_lt (closest r h)
      · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
    have x := (addr r).isLt
    have y := (addr last).isLt
    have zlim := va.isLt
    simp only [BitVec.toNat_sub] at order bound
    omega
  refine ⟨fun r h => (info r h).1,?_⟩
  let offsets := rows.map fun r => (addr r).toNat % 4096
  have len : offsets.length = rows.length := List.length_map _
  have bounds (i) (mem : i ∈ offsets) : 4096 - rows.length ≤ i ∧ i < 4096 := by
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨(info r h).2,Nat.mod_lt _ (by decide)⟩
  have sorted : offsets.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    have order : rows.Pairwise (fun a b =>
        0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
      gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine order.imp_of_mem ?_
    intro a b ha hb step
    have low := (info b hb).2
    simp only [BitVec.toNat_sub] at step
    have x := (addr a).isLt
    have y := (addr b).isLt
    omega
  have eq := fill_range offsets (4096 - rows.length) sorted bounds (by omega)
  rw [len] at eq
  exact eq

end IsaWitness.Chip.GB10
end
