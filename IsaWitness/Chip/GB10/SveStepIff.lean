/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitStep
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_step_iff {real : Type} [SailReal real]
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
    (∀ a ∈ rows.map Prod.fst, ∀ b ∈ rows.map Prod.fst, project a = project b → a = b) →
    ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat), k < bytes.length →
      let commit := fun (n : Nat) (a : BitVec 64) =>
        if (true,a) ∈ bytes.take n then newMem a else before a
      ∃ va : Nat, (rows.drop k).head? = some (some va,1,true) ∧
        commit k (project (some va)) = before (project (some va)) ∧
        commit (k+1) (project (some va)) = newMem (project (some va)) ∧
        (commit k = commit (k+1) ↔ before (project (some va)) = newMem (project (some va))) := by
  intro project rows accesses bytes inj before newMem k strict commit
  obtain ⟨va,head,fresh,_,step⟩ :=
    gb10_sve_commit_step H matched host wb aligned view p hp hit ok write project before newMem k strict
  change (rows.drop k).head? = some (some va,1,true) at head
  have present : some va ∈ rows.map Prod.fst := by
    have h := List.mem_of_mem_drop (List.mem_of_mem_head? head)
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  let target := project (some va)
  have absent : target ∉ (rows.take k).map (fun r => project r.1) := by
    intro found
    obtain ⟨r,hr,e⟩ := List.mem_map.mp found
    have same := inj _ (List.mem_map.mpr ⟨r,List.mem_of_mem_take hr,rfl⟩) _ present e
    exact fresh (List.mem_map.mpr ⟨r,hr,same⟩)
  have old : commit k target = before target :=
    (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok write project before newMem k target).2.2 absent
  change ∀ a, commit (k+1) a = if a = target then newMem a else commit k a at step
  have newAt : commit (k+1) target = newMem target := by rw [step,ite_eq_left rfl]
  refine ⟨va,head,old,newAt,?_,?_⟩
  · intro same
    exact old.symm.trans ((congrFun same target).trans newAt)
  · intro agree
    funext a
    by_cases hit : a = target
    · subst a
      exact old.trans (agree.trans newAt.symm)
    · rw [step,ite_eq_right hit]

end IsaWitness.Chip.GB10
end
