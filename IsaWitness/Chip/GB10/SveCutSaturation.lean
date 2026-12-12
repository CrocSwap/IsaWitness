/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000
theorem gb10_sve_cut_saturation {real : Type} [SailReal real]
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
    let bytes := flat xs
    bytes.length ≤ n →
      cut xs n = xs ∧ flat (cut xs n) = bytes ∧
      ∀ (α : Type) (mem new : BitVec 64 → α),
        let commit := fun k va => if (true,va) ∈ bytes.take k then new va else mem va
        commit n = commit bytes.length ∧
        commit n = (fun va => if (true,va) ∈ bytes then new va else mem va) := by
  intro rows xs flat bytes enough
  obtain ⟨eq,shape,_⟩ := gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
    project cut nil zero step n
  have size : xs.length = bytes.length := by
    change bytes = rows.map (fun row => (row.2.2, project row.1)) at shape
    simpa only [xs,List.length_map] using (congrArg List.length shape).symm
  have done : cut xs n = xs := eq.trans (List.take_of_length_le (size ▸ enough))
  refine ⟨done,congrArg flat done,?_⟩
  intro α mem new commit
  unfold commit
  rw [List.take_of_length_le enough,List.take_length]
  exact ⟨rfl,rfl⟩

end IsaWitness.Chip.GB10
end
