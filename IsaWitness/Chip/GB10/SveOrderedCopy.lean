/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
public import IsaWitness.Chip.GB10.SveTraceDistance
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

private theorem replay {α : Type} (xs : List (BitVec 64)) (old new : BitVec 64 → α) (va : BitVec 64) :
    xs.foldl (fun mem a x => if x = a then new x else mem x) old va =
      if va ∈ xs then new va else old va := by
  induction xs generalizing old with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : va ∈ xs <;> simp [List.mem_cons,h]

theorem gb10_sve_ordered_copy {α : Type} {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (project : Option Nat → BitVec 64) (old new : BitVec 64 → α) (n : Nat) (base : BitVec 64) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
    let touched := (rows.take n).map fun row => project row.1
    (∀ a ∈ rows, ∀ b ∈ rows, project a.1 = project b.1 → a.1 = b.1) →
    let ordered := touched.mergeSort fun a b => decide ((a - base).toNat ≤ (b - base).toNat)
    ordered.Perm touched ∧
    ordered.Pairwise (fun a b => (a - base).toNat < (b - base).toNat) ∧
    ordered.foldl (fun mem a x => if x = a then new x else mem x) old = copy := by
  intro rows accesses bytes copy touched inj ordered
  let le := fun a b : BitVec 64 => decide ((a - base).toNat ≤ (b - base).toNat)
  have perm : ordered.Perm touched := List.mergeSort_perm touched le
  have distinct : touched.Nodup := by
    apply List.pairwise_map.mpr
    have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    apply List.Pairwise.sublist (List.take_sublist n rows)
    refine dist.imp_of_mem ?_
    intro a b ha hb near eq
    have same := inj a ha b hb eq
    have lt := near.1
    rw [same,BitVec.sub_self] at lt
    contradiction
  have unique : ordered.Pairwise (· ≠ ·) := perm.nodup_iff.mpr distinct
  have sorted := List.pairwise_mergeSort (le := le)
    (by intro a b c; simp only [le,decide_eq_true_eq]; exact Nat.le_trans)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total _ _) touched
  refine ⟨perm,(sorted.and unique).imp ?_,?_⟩
  · intro a b pair
    refine Nat.lt_of_le_of_ne (of_decide_eq_true pair.1) ?_
    exact fun eq => pair.2 ((BitVec.sub_left_inj base).mp (BitVec.eq_of_toNat_eq eq))
  funext va
  rw [replay]
  have spec := gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project old new n va
  by_cases h : va ∈ touched
  · exact (ite_eq_left (perm.mem_iff.mpr h)).trans (spec.2.1 h).symm
  · exact (ite_eq_right (fun yes => h (perm.mem_iff.mp yes))).trans (spec.2.2 h).symm

end IsaWitness.Chip.GB10
end
