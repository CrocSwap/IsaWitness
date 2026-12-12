/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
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

private theorem replay (xs : List (Bool × BitVec 64)) (old new : BitVec 64 → BitVec 8) (va : BitVec 64) :
    xs.foldl (fun mem a x => if (true,x) = a then new x else mem x) old va =
      if (true,va) ∈ xs then new va else old va := by
  induction xs generalizing old with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : (true,va) ∈ xs <;> simp only [List.mem_cons,h,or_true,or_false,ite_true,ite_false]

theorem gb10_sve_commit_list {real : Type} [SailReal real]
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
    ∀ before after : BitVec 64 → BitVec 8,
      let write := fun (mem : BitVec 64 → BitVec 8) (a : Bool × BitVec 64) (x : BitVec 64) =>
        if (true,x) = a then after x else mem x
      let pending := fun x => if (true,x) ∈ (flat xs).take n then after x else before x
      (flat (cut xs n)).foldl write before = pending ∧
      ((flat xs).take n).foldl write before = pending := by
  intro rows xs flat before after write pending
  have eq : flat (cut xs n) = (flat xs).take n :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n).2.2
  have correct : ((flat xs).take n).foldl write before = pending :=
    funext (replay _ before after)
  rw [eq]
  exact ⟨correct,correct⟩

end IsaWitness.Chip.GB10
end
