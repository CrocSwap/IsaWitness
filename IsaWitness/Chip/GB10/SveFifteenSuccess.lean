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

private theorem omit_one {xs ys : List Nat} (sub : xs <+ ys)
    (size : xs.length + 1 = ys.length) :
    ∃ left i right, ys = left ++ i :: right ∧ xs = left ++ right := by
  induction sub with
  | slnil => contradiction
  | cons a s =>
    exact ⟨[],a,_,rfl,s.eq_of_length (Nat.succ.inj size)⟩
  | cons_cons a _ ih =>
    obtain ⟨left,i,right,h,g⟩ := ih (Nat.succ.inj size)
    exact ⟨a :: left,i,right,congrArg (a :: ·) h,congrArg (a :: ·) g⟩

/-- Fifteen rows omit exactly one index from an ordered 16-byte span.
This also holds if the cycle leaves EL0. -/
theorem gb10_sve_fifteen_success {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (count : (dataVATraceV3 (eventDelta s final)).length = 15) :
    ∃ (start : BitVec 64) (wr : Bool) (left : List Nat) (missing : Nat) (right : List Nat),
      List.range' 0 16 = left ++ missing :: right ∧ missing < 16 ∧
      (∀ j : Nat, j < 16 → (j ∉ left ++ right ↔ j = missing)) ∧
      dataVATraceV3 (eventDelta s final) = (left ++ right).map
        (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨xs,sub,rows⟩ := List.sublist_map_iff.mp span
  rw [rows,List.length_map] at count
  obtain ⟨l,i,r,full,cut⟩ := omit_one sub (by rw [count,List.length_range'])
  rw [cut] at rows
  have ordered : (List.range' 0 16).Pairwise (· < ·) := List.pairwise_lt_range' 1
  rw [full,List.pairwise_append,List.pairwise_cons] at ordered
  have inside : i ∈ List.range' 0 16 := by rw [full]; simp
  refine ⟨start,wr,l,i,r,full,by simpa using inside,?_,rows⟩
  intro j hj
  have mem : j ∈ List.range' 0 16 := by simpa using hj
  rw [full,List.mem_append,List.mem_cons] at mem
  constructor
  · intro absent
    rcases mem with h | h | h
    · exact False.elim (absent (List.mem_append_left _ h))
    · exact h
    · exact False.elim (absent (List.mem_append_right _ h))
  · rintro rfl present
    rcases List.mem_append.mp present with h | h
    · exact Nat.lt_irrefl _ (ordered.2.2 _ h _ List.mem_cons_self)
    · exact Nat.lt_irrefl _ (ordered.2.1.1 _ h)

end IsaWitness.Chip.GB10
end
