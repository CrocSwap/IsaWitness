/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitStep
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
theorem gb10_sve_alias_stall {real : Type} [SailReal real]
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
        bytes.take k ≠ bytes.take (k+1) ∧
        (commit k = commit (k+1) ↔
          (true,project (some va)) ∈ bytes.take k ∨
          before (project (some va)) = newMem (project (some va))) := by
  intro project rows accesses bytes before newMem k strict commit
  obtain ⟨va,headVA,fresh,ext,update⟩ :=
    gb10_sve_commit_step H matched host wb aligned view p hp hit ok write project before newMem k strict
  refine ⟨va,headVA,fresh,?_,?_⟩
  · intro eq
    have bad := congrArg List.length eq
    rw [List.length_take,List.length_take] at bad
    omega
  let target := project (some va)
  have upd (a) : commit (k+1) a = if a = target then newMem a else commit k a := update a
  constructor
  · intro eq
    by_cases seen : (true,target) ∈ bytes.take k
    · exact Or.inl seen
    right
    have same := congrFun eq target
    rw [upd,ite_eq_left rfl] at same
    unfold commit at same
    rw [ite_eq_right seen] at same
    exact same
  · intro prior
    funext a
    rw [upd]
    by_cases e : a = target
    · subst a
      rw [ite_eq_left rfl]
      change (if (true,target) ∈ bytes.take k then newMem target else before target) = newMem target
      rcases prior with seen | same
      · exact ite_eq_left seen
      · change before target = newMem target at same
        simp [same]
    · rw [ite_eq_right e]

end IsaWitness.Chip.GB10
end
