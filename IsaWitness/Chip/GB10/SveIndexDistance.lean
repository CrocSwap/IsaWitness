/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List

theorem sve_index_gap {xs : List Nat} (inc : xs.Pairwise (· < ·))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (le : i ≤ j) :
    j - i ≤ xs[j] - xs[i] := by
  suffices aux : xs[i] + (j - i) ≤ xs[j] by omega
  induction le with
  | refl => simp
  | @step j h ih =>
    have prev : j < xs.length := Nat.lt_of_succ_lt hj
    rw [Nat.succ_sub h,Nat.add_succ]
    exact Nat.le_trans (Nat.succ_le_succ (ih prev))
      (List.pairwise_iff_getElem.mp inc j j.succ prev hj (Nat.lt_succ_self _))

theorem gb10_sve_index_distance {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∀ (i j : Nat) (_ : i < rows.length) (_ : j < rows.length), i ≤ j →
      j - i ≤ (addr rows[j] - addr rows[i]).toNat ∧ (addr rows[j] - addr rows[i]).toNat ≤ 15 := by
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨xs,sub,rows⟩ := List.sublist_map_iff.mp span
  rw [rows]
  intro rows₀ addr i j hi hj le
  unfold rows₀ at hi hj ⊢; unfold addr
  rw [List.length_map] at hi hj
  rw [List.getElem_map,List.getElem_map]
  have inc : xs.Pairwise (· < ·) := (List.pairwise_lt_range' 1).sublist sub
  have gap := sve_index_gap inc hi hj le
  have lt : xs[i] ≤ xs[j] := by
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · exact Nat.le_refl _
    exact Nat.le_of_lt (List.pairwise_iff_getElem.mp inc i j hi hj h)
  have bound : xs[j] < 16 := by simpa using sub.subset (List.getElem_mem hj)
  generalize xs[i] = a at *
  generalize xs[j] = b at *
  have eq : (b : Int) = a + ((b - a : Nat) : Int) := by omega
  have small : (BitVec.ofInt 64 (b - a : Nat)).toNat = b - a := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show b - a < 2 ^ 64 by omega))]
    rfl
  have diff : (BitVec.ofNat 64 (start + BitVec.ofInt 64 b).toNat -
      BitVec.ofNat 64 (start + BitVec.ofInt 64 a).toNat).toNat = b - a := by
    rw [BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,
      eq,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.add_comm _ (BitVec.ofInt 64 (b - a : Nat)),
      BitVec.add_sub_cancel,small]
  dsimp only [Option.getD]
  rw [diff]
  omega

end IsaWitness.Chip.GB10
end
