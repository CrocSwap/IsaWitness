/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCutInjective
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
theorem gb10_sve_canonical_separation {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ m n, (∀ before newMem, commit before newMem m = commit before newMem n) ↔
      bytes.take m = bytes.take n := by
  intro project rows accesses bytes commit m n
  constructor
  · intro same
    have eq : min m bytes.length = min n bytes.length :=
      (gb10_sve_cut_injective H matched host wb aligned view p hp hit ok write
        (fun _ => 0) (fun _ => 1) (fun _ _ => by decide) m n).mp (same _ _)
    by_cases h : m = n
    · rw [h]
    rw [List.take_of_length_le (by omega : bytes.length ≤ m),
        List.take_of_length_le (by omega : bytes.length ≤ n)]
  · intro eq before newMem
    funext va
    unfold commit
    rw [eq]

end IsaWitness.Chip.GB10
end
