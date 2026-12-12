/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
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
theorem gb10_sve_delta_copy {real : Type} [SailReal real]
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
    ∀ before newMem m n, m ≤ n →
      let more := (bytes.take n).drop m
      let replay := fun va => if (true,va) ∈ more then newMem va else commit before newMem m va
      replay = commit before newMem n ∧
      more.length ≤ n - m ∧
      ∀ va, (false,va) ∈ bytes → replay va = before va := by
  intro project accesses bytes commit before newMem m n le more replay
  have split : bytes.take m ++ more = bytes.take n := by
    have eq := List.take_append_drop m (bytes.take n)
    rw [List.take_take,Nat.min_eq_left le] at eq
    exact eq
  have eq : replay = commit before newMem n := by
    funext va
    unfold replay commit
    rw [← split]
    by_cases yes : (true,va) ∈ more <;> simp [yes]
  refine ⟨eq,?_,?_⟩
  · unfold more
    rw [List.length_drop,List.length_take]
    omega
  intro va read
  rw [eq]
  have safe := gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va read
  exact ite_eq_right (fun h => safe (List.take_subset n bytes h))

end IsaWitness.Chip.GB10
end
