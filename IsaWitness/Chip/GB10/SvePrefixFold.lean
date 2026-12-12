/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePrefixIdempotent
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
theorem gb10_sve_prefix_fold {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem (cuts : List Nat),
      let result := cuts.foldl (fun mem n => commit mem newMem n) before
      result = commit before newMem (cuts.foldl max 0) ∧
      ∀ va, (false,va) ∈ bytes → result va = before va := by
  intro project accesses bytes commit before newMem cuts result
  have pair := gb10_sve_prefix_idempotent H matched host wb aligned view p hp hit ok project before newMem
  have fold (k : Nat) :
      cuts.foldl (fun mem n => commit mem newMem n) (commit before newMem k) =
        commit before newMem (cuts.foldl max k) := by
    induction cuts generalizing k with
    | nil => rfl
    | cons n ns ih =>
      have step : commit (commit before newMem k) newMem n = commit before newMem (max k n) :=
        (pair k n).1
      simp only [List.foldl_cons,step]
      exact ih _
  have zero : commit before newMem 0 = before := by
    funext va
    simp [commit]
  have eq := fold 0
  rw [zero] at eq
  refine ⟨eq,?_⟩
  intro va read
  have same : commit (commit before newMem 0) newMem (cuts.foldl max 0) va = before va :=
    (pair 0 _).2 va read
  rw [zero] at same
  exact (congrFun eq va).trans same

end IsaWitness.Chip.GB10
end
