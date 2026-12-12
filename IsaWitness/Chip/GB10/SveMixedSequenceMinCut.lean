/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceEndpoint
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_sequence_min_cut {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ (α : Type) (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        let result := steps.foldl copy old
        ∃ k ≤ rows.length,
          (k = 0 ∨ ∃ i, ∃ hi : i < rows.length, k = i+1 ∧ result (addr rows[i]) ≠ old (addr rows[i])) ∧
          (∀ i (hi : i < rows.length), result (addr rows[i]) ≠ old (addr rows[i]) → i < k) ∧
          ∀ n, (k ≤ n ↔ copy old (n,result) = result) ∧
            (k ≤ n ↔ ∃ payload, copy old (n,payload) = result) := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_⟩ :=
    gb10_sve_mixed_sequence_endpoint H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy result
  let enough := fun n : Nat => ∀ i (hi : i < rows.length),
    result (addr rows[i]) ≠ old (addr rows[i]) → i < n
  have least (n : Nat) (hn : enough n) :
      ∃ k ≤ n, enough k ∧ (k = 0 ∨ ∃ i, ∃ hi : i < rows.length,
        k = i+1 ∧ result (addr rows[i]) ≠ old (addr rows[i])) := by
    induction n with
    | zero => exact ⟨0,Nat.le_refl _,hn,Or.inl rfl⟩
    | succ n ih =>
      by_cases h : enough n
      · obtain ⟨k,le,rest⟩ := ih h
        exact ⟨k,by omega,rest⟩
      refine ⟨n+1,Nat.le_refl _,hn,Or.inr ?_⟩
      apply Classical.byContradiction
      intro no
      apply h
      intro i hi diff
      have lt := hn i hi diff
      have ne : n+1 ≠ i+1 := fun eq => no ⟨i,hi,eq,diff⟩
      omega
  obtain ⟨k,cap,bound,last⟩ := least rows.length (fun _ hi _ => hi)
  refine ⟨k,cap,last,bound,?_⟩
  have rule (a b : BitVec 64 → α) (m : Nat) (x : BitVec 64) :
      (x ∈ (rows.take m).map addr → copy a (m,b) x = b x) ∧
      (x ∉ (rows.take m).map addr → copy a (m,b) x = a x) :=
    (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok isStore
      (fun y => BitVec.ofNat 64 (y.getD 0)) a b m x).2
  intro n
  have build (le : k ≤ n) : copy old (n,result) = result := by
    funext x
    by_cases hit : x ∈ (rows.take n).map addr
    · exact (rule old result n x).1 hit
    rw [(rule old result n x).2 hit]
    by_cases mem : x ∈ rows.map addr
    · obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
      rw [List.getElem_map] at eq
      rw [List.length_map] at hi
      subst x
      apply Classical.byContradiction
      intro ne
      have lt := bound i hi (Ne.symm ne)
      have small : i < (rows.take n).length := by rw [List.length_take]; omega
      have h := List.getElem_mem small
      rw [List.getElem_take] at h
      exact hit (List.mem_map.mpr ⟨rows[i],h,rfl⟩)
    have stable (ops : List (Nat × (BitVec 64 → α))) (base : BitVec 64 → α) :
        ops.foldl copy base x = base x := by
      induction ops generalizing base with
      | nil => rfl
      | cons op tail ih =>
        refine (ih (copy base op)).trans ((rule base op.2 op.1 x).2 ?_)
        intro h
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
        exact mem (List.mem_map.mpr ⟨r,List.mem_of_mem_take hr,eq⟩)
    exact (stable steps old).symm
  have need (payload : BitVec 64 → α) (same : copy old (n,payload) = result) : k ≤ n := by
    rcases last with z | ⟨i,hi,eq,diff⟩
    · omega
    by_cases h : i < n
    · omega
    have order : rows.Pairwise (fun a b =>
        0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
      gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    apply False.elim
    apply diff
    rw [← same]
    apply (rule old payload n _).2
    intro mem
    obtain ⟨j,hj,sameAddr⟩ := List.getElem_of_mem mem
    rw [List.getElem_map,List.getElem_take] at sameAddr
    rw [List.length_map,List.length_take] at hj
    have lt := (List.pairwise_iff_getElem.mp order j i (by omega) hi (by omega)).1
    rw [sameAddr,BitVec.sub_self] at lt
    contradiction
  exact ⟨⟨build,need result⟩,⟨fun h => ⟨result,build h⟩,fun ⟨p,h⟩ => need p h⟩⟩
end IsaWitness.Chip.GB10
end
