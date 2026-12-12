/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBareCut
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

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

theorem gb10_sve_zero_traffic {real : Type} [SailReal real]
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
    (n repeats : Nat) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    (n = 0 ∨ rows = []) →
    let observations := List.replicate repeats (cut xs n)
    observations.length = repeats ∧ observations.flatten = [] ∧
      (observations.map flat).flatten = [] ∧
      ∀ before after : BitVec 64 → BitVec 8,
        observations.foldl (fun mem _ va =>
          if (true,va) ∈ (flat xs).take n then after va else mem va) before = before := by
  intro rows xs flat empty observations
  obtain ⟨noRows,noBytes,unchanged⟩ :=
    gb10_sve_bare_cut H matched host wb aligned view p hp hit ok project cut nil zero step n empty
  unfold observations
  refine ⟨List.length_replicate,?_⟩
  induction repeats with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_cons,List.flatten_cons]
    refine ⟨?_,?_,?_⟩
    · rw [ih.1,List.append_nil]
      exact noRows
    · rw [ih.2.1,List.append_nil]
      exact noBytes
    · intro before after
      rw [List.foldl_cons]
      exact (ih.2.2 _ after).trans (unchanged before after)

end IsaWitness.Chip.GB10
end
