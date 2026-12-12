/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitStep
public import IsaWitness.Chip.GB10.SveStepIff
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
theorem gb10_sve_commit_incomplete {real : Type} [SailReal real]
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
        (∀ m : Nat, k < m → commit m (project (some va)) = newMem (project (some va))) ∧
        (before (project (some va)) ≠ newMem (project (some va)) →
          commit k ≠ commit bytes.length) := by
  intro project rows accesses bytes inj before newMem k strict commit
  obtain ⟨va,head,old,_,_⟩ := gb10_sve_step_iff H matched host wb aligned view p hp hit ok
    write project inj before newMem k strict
  obtain ⟨other,h,_,ext,_⟩ := gb10_sve_commit_step H matched host wb aligned view p hp hit ok
    write project before newMem k strict
  rw [head] at h
  cases h
  let target := project (some va)
  have changed (m : Nat) (later : k < m) : commit m target = newMem target := by
    have nextMem : (true,target) ∈ bytes.take (k+1) := by
      change bytes.take (k+1) = bytes.take k ++ [(true,target)] at ext
      rw [ext]
      simp
    exact ite_eq_left ((List.take_prefix_take_left later).subset nextMem)
  refine ⟨va,head,old,changed,?_⟩
  intro diff same
  exact diff (old.symm.trans ((congrFun same target).trans (changed _ strict)))

end IsaWitness.Chip.GB10
end
