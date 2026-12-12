/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextUncommitted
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
theorem gb10_sve_commit_step {real : Type} [SailReal real]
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
    ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat), k < bytes.length →
      let commit := fun (n : Nat) (a : BitVec 64) =>
        if (true,a) ∈ bytes.take n then newMem a else before a
      ∃ va : Nat, (rows.drop k).head? = some (some va,1,true) ∧
        some va ∉ (rows.take k).map Prod.fst ∧
        bytes.take (k+1) = bytes.take k ++ [(true,project (some va))] ∧
        ∀ a, commit (k+1) a = if a = project (some va) then newMem a else commit k a := by
  intro project rows accesses bytes before newMem k strict commit
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have lt := strict
  rw [flat,List.length_map] at lt
  have total : (rows.map (fun r => r.2.1)).sum = rows.length := by
    have all : rows.map (fun r => r.2.1) = rows.map (fun _ => 1) := by
      apply List.map_congr_left
      intro r hr
      obtain ⟨_,_,rfl,_⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 r hr
      rfl
    rw [all]
    clear all
    generalize rows = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  obtain ⟨_,va,next,fresh,_⟩ :=
    gb10_sve_next_uncommitted H matched host wb aligned view p hp hit ok write k (total.symm ▸ lt)
  change (rows.drop k).head? = some (some va,1,true) at next
  rw [List.drop_eq_getElem_cons lt,List.head?_cons] at next
  have step : bytes.take (k+1) = bytes.take k ++ [(true,project (some va))] := by
    rw [flat,← List.map_take,← List.map_take,← List.take_append_getElem lt,
      List.map_append,Option.some.inj next]
    rfl
  refine ⟨va,?_,fresh,step,?_⟩
  · rw [List.drop_eq_getElem_cons lt,List.head?_cons,next]
  intro a
  unfold commit
  rw [step]
  by_cases eq : a = project (some va) <;> simp [eq]

end IsaWitness.Chip.GB10
end
