/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveFullStart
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
theorem gb10_sve_last_hidden {real : Type} [SailReal real]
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
    (full : (dataVATraceV3 (eventDelta s final)).length = 16) :
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let flat := fun ys : List (Bool × BitVec 64 × Nat) =>
      ys.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∃ (start : BitVec 64) (wr : Bool),
      rows.head? = some (some start.toNat,1,wr) ∧
      (cut xs 15).length = 15 ∧
      xs = cut xs 15 ++ [(wr,project (some (start + 15#64).toNat),1)] ∧
      flat xs = flat (cut xs 15) ++ [(wr,project (some (start + 15#64).toNat))] := by
  intro rows xs flat
  obtain ⟨start,wr,head,trace,_⟩ := gb10_sve_full_start H matched host wb aligned view p hp hit ok full
  have eq : cut xs 15 = xs.take 15 :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step 15).1
  let f := fun i : Nat => (wr,project (some (start + BitVec.ofInt 64 i).toNat),1)
  have split : xs = (List.range' 0 15).map f ++ [(wr,project (some (start + 15#64).toNat),1)] := by
    unfold xs rows
    rw [trace,List.map_map,List.range'_1_concat (n := 15),List.map_append]
    rfl
  have pre : cut xs 15 = (List.range' 0 15).map f := by
    rw [eq,split]
    apply List.take_left'
    rw [List.length_map,List.length_range']
  have endRow : xs = cut xs 15 ++ [(wr,project (some (start + 15#64).toNat),1)] :=
    by rw [pre]; exact split
  refine ⟨start,wr,head,by rw [pre,List.length_map,List.length_range'],endRow,?_⟩
  conv => lhs; rw [endRow]
  unfold flat
  rw [List.flatMap_append]
  simp [show List.range 1 = [0] by rfl]

end IsaWitness.Chip.GB10
end
