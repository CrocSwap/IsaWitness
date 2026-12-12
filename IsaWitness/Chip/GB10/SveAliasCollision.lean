/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasStall
public import IsaWitness.Chip.GB10.SveStoreNoRead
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
theorem gb10_sve_alias_collision {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    ∀ project : Option Nat → BitVec 64,
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ¬ (rows.map fun r => project r.1).Nodup →
    ∃ k, 0 < k ∧ k < bytes.length ∧ bytes.take k ≠ bytes.take (k+1) ∧
      ∀ before newMem : BitVec 64 → BitVec 8,
        let commit := fun n a => if (true,a) ∈ bytes.take n then newMem a else before a
        commit k = commit (k+1) := by
  intro project rows accesses bytes collision
  let f := fun r : Option Nat × Nat × Bool => project r.1
  have dup (xs : List (Option Nat × Nat × Bool)) (bad : ¬ (xs.map f).Nodup) :
      ∃ pre r post, xs = pre ++ r :: post ∧ f r ∈ pre.map f := by
    induction xs with
    | nil => simp at bad
    | cons a xs ih =>
      rw [List.map_cons,List.nodup_cons] at bad
      by_cases seen : f a ∈ xs.map f
      · obtain ⟨r,hr,eq⟩ := List.mem_map.mp seen
        obtain ⟨l,t,rfl⟩ := List.append_of_mem hr
        exact ⟨a :: l,r,t,rfl,by simp [eq]⟩
      · obtain ⟨pre,r,post,eq,h⟩ := ih (fun nd => bad ⟨seen,nd⟩)
        exact ⟨a :: pre,r,post,by rw [eq,List.cons_append],List.mem_cons_of_mem _ h⟩
  obtain ⟨pre,r,post,split,seen⟩ := dup rows collision
  have strict : pre.length < bytes.length := by
    have flat : bytes = rows.map (fun a => (a.2.2,project a.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) pre.length).2.1
    rw [flat,List.length_map,split,List.length_append,List.length_cons]
    omega
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp seen
  have mem : a ∈ rows := by rw [split]; exact List.mem_append_left _ ha
  obtain ⟨_,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok write _ mem
  refine ⟨pre.length,List.length_pos_of_mem ha,strict,?_,?_⟩
  · exact (gb10_sve_alias_stall H matched host wb aligned view p hp hit ok write project
      (fun _ => 0) (fun _ => 1) pre.length strict).choose_spec.2.2.1
  intro before newMem commit
  obtain ⟨va,head,_,_,iff⟩ := gb10_sve_alias_stall H matched host wb aligned view p hp hit ok
    write project before newMem pre.length strict
  change (rows.drop pre.length).head? = _ at head
  rw [split,List.drop_left,List.head?_cons] at head
  have hr := Option.some.inj head
  subst r
  apply iff.mpr
  left
  have flat : bytes = rows.map (fun a => (a.2.2,project a.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) pre.length).2.1
  change (true,project (some va)) ∈ bytes.take pre.length
  rw [flat,← List.map_take,split,List.take_left]
  exact List.mem_map.mpr ⟨_,ha,Prod.ext rfl eq⟩

end IsaWitness.Chip.GB10
end
