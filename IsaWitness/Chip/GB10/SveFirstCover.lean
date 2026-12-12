/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAliasIff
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
private theorem seen_iff {α : Type} [DecidableEq α] (xs : List α) (x : α)
    (h : x ∈ xs) (n : Nat) : x ∈ xs.take n ↔ xs.idxOf x < n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons a xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases e : a = x
      · subst a
        simp
      · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm e)
        simp [List.idxOf_cons,e,Ne.symm e,ih mem]

theorem gb10_sve_first_cover {real : Type} [SailReal real]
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
    ∀ k, (∀ before newMem, commit before newMem k = commit before newMem bytes.length) ↔
      least ≤ k := by
  intro project accesses bytes commit firstEnds least k
  have cover : (∀ before newMem, commit before newMem k = commit before newMem bytes.length) ↔
      ∀ va, (true,va) ∈ bytes → (true,va) ∈ bytes.take k := by
    by_cases le : k ≤ bytes.length
    · have law := (gb10_sve_alias_iff H matched host wb aligned view p hp hit ok
        project k bytes.length le).1
      constructor
      · intro same va mem
        have split : (true,va) ∈ bytes.take k ++ bytes.drop k := by
          rw [List.take_append_drop]
          exact mem
        rcases List.mem_append.mp split with h | h
        · exact h
        · exact law.mp same va (by rw [List.take_length]; exact h)
      · intro all
        apply law.mpr
        intro va h
        exact all va (List.mem_of_mem_take (List.mem_of_mem_drop h))
    · have full := List.take_of_length_le (show bytes.length ≤ k by omega)
      simp [commit,full]
  rw [cover]
  unfold least
  rw [List.max_le_iff]
  constructor
  · intro all n h
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.zero_le _
    obtain ⟨⟨wr,va⟩,hv,rfl⟩ := List.mem_map.mp mem
    cases wr
    · exact Nat.zero_le _
    · exact (seen_iff bytes _ hv k).mp (all va hv)
  · intro lim va h
    apply (seen_iff bytes _ h k).mpr
    exact lim _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(true,va),h,rfl⟩))

end IsaWitness.Chip.GB10
end
