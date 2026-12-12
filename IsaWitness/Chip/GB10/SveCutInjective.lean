/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStrictGrowth
public import IsaWitness.Chip.GB10.SveTraceSpan
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_cut_injective {real : Type} [SailReal real]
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
    ∀ before new : BitVec 64 → BitVec 8,
    (∀ va, (true,va) ∈ bytes → before va ≠ new va) →
    let commit := fun n va => if (true,va) ∈ bytes.take n then new va else before va
    ∀ m n, commit m = commit n ↔ min m bytes.length = min n bytes.length := by
  intro project rows accesses bytes before new different commit m n
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have restore (a) (ha : a ∈ rows.map Prod.fst) : some (project a).toNat = a := by
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset hr)
    simp [project]
  have inj : ∀ a ∈ rows.map Prod.fst, ∀ b ∈ rows.map Prod.fst, project a = project b → a = b := by
    intro a ha b hb eq
    exact (restore a ha).symm.trans ((congrArg (fun v : BitVec 64 => some v.toNat) eq).trans (restore b hb))
  have separate (i j : Nat) (lt : i < j) (strict : i < bytes.length) : commit i ≠ commit j := by
    obtain ⟨va,_,_,added⟩ := gb10_sve_strict_growth H matched host wb aligned view p hp hit ok
      write project inj i strict
    obtain ⟨present,absent⟩ := (added va).mpr rfl
    have later : (true,va) ∈ bytes.take j := by
      have h : (true,va) ∈ (bytes.take j).take (i+1) := by
        rw [List.take_take,Nat.min_eq_left lt]
        exact present
      exact List.mem_of_mem_take h
    intro same
    have e := congrFun same va
    unfold commit at e
    change (true,va) ∉ bytes.take i at absent
    simp only [absent,later,ite_false,ite_true] at e
    exact different va (List.mem_of_mem_take later) e
  constructor
  · intro eq
    rcases Nat.lt_trichotomy m n with h | h | h
    · by_cases hs : m < bytes.length
      · exact False.elim (separate m n h hs eq)
      · omega
    · rw [h]
    · by_cases hs : n < bytes.length
      · exact False.elim (separate n m h hs eq.symm)
      · omega
  · intro h
    by_cases same : m = n
    · rw [same]
    unfold commit
    rw [List.take_of_length_le (show bytes.length ≤ m by omega),
      List.take_of_length_le (show bytes.length ≤ n by omega)]

end IsaWitness.Chip.GB10
end
