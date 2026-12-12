/- SPDX-License-Identifier: Apache-2.0 -/
module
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
theorem gb10_sve_cut_copy {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (project : Option Nat → BitVec 64)
    (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat))
    (nil : ∀ n, cut [] n = [])
    (zero : ∀ wr va tail, cut ((wr,va,1) :: tail) 0 = [])
    (step : ∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n)
    (n : Nat) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ before newMem : BitVec 64 → BitVec 8,
      (fun va => if (true,va) ∈ (flat xs).take n then newMem va else before va) =
      (fun va => if (true,va) ∈ flat (cut xs n) then newMem va else before va) ∧
      (flat (cut xs n)).length = min n rows.length := by
  intro rows xs flat before newMem
  obtain ⟨_,allBytes,cutBytes⟩ := gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
    project cut nil zero step n
  have eq : flat (cut xs n) = (flat xs).take n := cutBytes
  have eqAll : flat xs = rows.map (fun row => (row.2.2,project row.1)) := allBytes
  rw [eq, List.length_take, eqAll, List.length_map]
  exact ⟨rfl,rfl⟩

end IsaWitness.Chip.GB10
end
