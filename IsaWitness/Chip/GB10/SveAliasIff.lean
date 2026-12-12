/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDeltaCopy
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
theorem gb10_sve_alias_iff {real : Type} [SailReal real]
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
    ∀ m n, m ≤ n →
      let more := (bytes.take n).drop m
      ((∀ before newMem, commit before newMem m = commit before newMem n) ↔
        ∀ va, (true,va) ∈ more → (true,va) ∈ bytes.take m) ∧
      ∀ before newMem, commit before newMem m = commit before newMem n ↔
        ∀ va, (true,va) ∈ more → (true,va) ∉ bytes.take m → before va = newMem va := by
  intro project accesses bytes commit m n le more
  have law (before newMem) : commit before newMem m = commit before newMem n ↔
      ∀ va, (true,va) ∈ more → (true,va) ∉ bytes.take m → before va = newMem va := by
    have eq : (fun va => if (true,va) ∈ more then newMem va else commit before newMem m va) =
        commit before newMem n :=
      (gb10_sve_delta_copy H matched host wb aligned view p hp hit ok project before newMem m n le).1
    rw [← eq]
    constructor
    · intro same va added fresh
      have point := congrFun same va
      unfold commit at point
      simpa [added,fresh] using point
    · intro unchanged
      funext va
      by_cases added : (true,va) ∈ more
      · unfold commit
        by_cases prior : (true,va) ∈ bytes.take m
        · simp [added,prior]
        · simp [added,prior,unchanged va added prior]
      · simp [added]
  refine ⟨?_,law⟩
  constructor
  · intro allEq va added
    apply Classical.byContradiction
    intro fresh
    have bad : (0 : BitVec 8) = 1 :=
      (law (fun _ => 0) (fun _ => 1)).mp (allEq _ _) va added fresh
    exact (by decide : (0 : BitVec 8) ≠ 1) bad
  · intro covered before newMem
    exact (law before newMem).mpr fun va added fresh => False.elim (fresh (covered va added))

end IsaWitness.Chip.GB10
end
