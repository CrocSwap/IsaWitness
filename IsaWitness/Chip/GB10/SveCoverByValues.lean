/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFirstCover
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
theorem gb10_sve_cover_by_values {real : Type} [SailReal real]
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
    let firstEnds := 0 :: bytes.map fun b => if b.1 then bytes.idxOf b + 1 else 0
    let least := firstEnds.max (by simp [firstEnds])
    ∀ before newMem k,
      (∀ va, (true,va) ∈ bytes → before va ≠ newMem va) →
      (commit before newMem k = commit before newMem bytes.length ↔
        ∀ va, (true,va) ∈ bytes → (true,va) ∈ bytes.take k) ∧
      (commit before newMem k = commit before newMem bytes.length ↔ least ≤ k) := by
  intro project accesses bytes commit firstEnds least before newMem k diff
  have necessary (eq : commit before newMem k = commit before newMem bytes.length)
      (va) (mem : (true,va) ∈ bytes) : (true,va) ∈ bytes.take k := by
    apply Classical.byContradiction
    intro missing
    have atVa := congrFun eq va
    unfold commit at atVa
    exact diff va mem (by simpa [missing,mem] using atVa)
  have sufficient (cover : ∀ va, (true,va) ∈ bytes → (true,va) ∈ bytes.take k)
      (old new) : commit old new k = commit old new bytes.length := by
    funext va
    have iff : (true,va) ∈ bytes.take k ↔ (true,va) ∈ bytes :=
      ⟨List.mem_of_mem_take,cover va⟩
    simp only [commit,List.take_length,iff]
  have law := gb10_sve_first_cover H matched host wb aligned view p hp hit ok project k
  exact ⟨⟨necessary,fun cov => sufficient cov before newMem⟩,
    ⟨fun eq => law.mp (sufficient (necessary eq)),fun ge => law.mpr ge before newMem⟩⟩

end IsaWitness.Chip.GB10
end
