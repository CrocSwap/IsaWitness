/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_line_boundary {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      let attempts := ((dataVATraceV3 (eventDelta s final)).map fun row =>
        BitVec.ofNat 64 (row.1.getD 0)) ++ [va]
      let line := fun a : BitVec 64 => a.toNat / 64
      ((attempts.zip attempts.tail).filter fun ab => line ab.1 != line ab.2).length ≤ 1 := by
  intro above pos store
  obtain ⟨va,u,z,d,byte,call,miss,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro attempts line
  let R := fun a b : BitVec 64 => 0 < (b-a).toNat ∧ (b-a).toNat ≤ 15
  have ordered : attempts.Pairwise R := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (gb10_sve_trace_distance H matched host wb aligned view p hp hit ok),
      by simp,?_⟩
    intro a ha b hb
    obtain ⟨row,h,rfl⟩ := List.mem_map.mp ha
    obtain rfl := List.mem_singleton.mp hb
    exact near row h
  have stableLine (a b c : BitVec 64) (ab : R a b) (ac : R a c) (bc : R b c)
      (diff : line a ≠ line b) : line b = line c := by
    unfold R at ab ac bc
    unfold line at diff ⊢
    rw [BitVec.toNat_sub] at ab ac bc
    have x := a.isLt
    have y := b.isLt
    have z := c.isLt
    omega
  let changes := fun xs : List (BitVec 64) =>
    ((xs.zip xs.tail).filter fun ab => line ab.1 != line ab.2).length
  have step (a b : BitVec 64) (xs : List (BitVec 64)) :
      changes (a :: b :: xs) = if line a = line b then changes (b :: xs) else changes (b :: xs) + 1 := by
    by_cases h : line a = line b <;> simp [changes,h]
  have same (b : BitVec 64) (xs : List (BitVec 64)) (all : ∀ c ∈ xs, line b = line c) :
      changes (b :: xs) = 0 := by
    induction xs generalizing b with
    | nil => rfl
    | cons c xs ih =>
      have e := all c List.mem_cons_self
      rw [step,ite_eq_left e]
      exact ih c (fun t ht => e.symm.trans (all t (List.mem_cons_of_mem _ ht)))
  change changes attempts ≤ 1
  generalize attempts = xs at ordered ⊢
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons b xs =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
      rw [step]
      split
      · exact ih rest
      · rename_i diff
        have eq := same b xs (fun c hc => stableLine a b c (first _ List.mem_cons_self)
          (first _ (List.mem_cons_of_mem _ hc)) ((List.pairwise_cons.mp rest).1 _ hc) diff)
        exact Nat.succ_le_succ (Nat.le_of_eq eq)
end IsaWitness.Chip.GB10
end
