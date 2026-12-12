/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SvePendingGap
public import IsaWitness.Chip.GB10.SveCycleUnique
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

theorem gb10_sve_pending_next {real : Type} [SailReal real]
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
    let observed := flat (cut xs n)
    let complete := flat xs
    0 < n → n < complete.length →
      (∀ a ∈ rows.map Prod.fst, ∀ b ∈ rows.map Prod.fst, project a = project b → a = b) →
      ∃ (wr : Bool) (va : BitVec 64) (tail : List (Bool × BitVec 64)),
        complete = observed ++ (wr,va) :: tail ∧
        va ∉ observed.map Prod.snd ∧ va ∉ tail.map Prod.snd ∧
        ∀ other, (complete.drop n).head?.map Prod.snd = some other ↔ other = va := by
  intro rows xs flat observed complete positive strict inj
  have gap := gb10_sve_pending_gap H matched host wb aligned view p hp hit ok
    project cut nil zero step n positive strict
  have splitRows : complete = observed ++ complete.drop n := gap.2.2.2.2.1
  have whole : complete = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project cut nil zero step n).2.1
  have unique : (complete.map Prod.snd).Nodup := by
    have raw := (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
    rw [whole,List.map_map]
    change (rows.map (project ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    apply List.pairwise_map.mpr
    refine raw.imp_of_mem ?_
    intro a b ha hb ne eq
    exact ne (inj a ha b hb eq)
  have next := List.drop_eq_getElem_cons strict
  rw [next] at splitRows
  have joined : ((observed ++ complete[n] :: complete.drop (n+1)).map Prod.snd).Nodup := by
    rw [← splitRows]
    exact unique
  rw [List.map_append,List.map_cons] at joined
  obtain ⟨_,rest,apart⟩ := List.pairwise_append.mp joined
  refine ⟨complete[n].1,complete[n].2,complete.drop (n+1),splitRows,
    fun h => apart _ h _ List.mem_cons_self rfl,(List.nodup_cons.mp rest).1,?_⟩
  intro other
  rw [next,List.head?_cons,Option.map_some,Option.some.injEq,eq_comm]

end IsaWitness.Chip.GB10
end
