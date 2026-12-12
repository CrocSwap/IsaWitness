/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultAfter
public import IsaWitness.Chip.GB10.SveRelativeOrder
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
theorem gb10_sve_candidates_fresh {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      ∀ before row after, first :: rest = before ++ row :: after →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let j := (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
      let candidates := (List.range' (j+1) (15-j)).map (fun i => start + BitVec.ofNat 64 i)
      j ≤ 14 ∧ candidates.length = 15-j ∧
      (∀ va ∈ candidates, some va.toNat ∉ (before ++ [row]).map Prod.fst) ∧
      ∃ va ∈ candidates,
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq before row after cut start j candidates
  have seen : row ∈ first :: rest := by rw [cut]; simp
  obtain ⟨bound,size,call⟩ :=
    gb10_sve_fault_after H matched host wb aligned view p hp hit ok above first rest eq row seen
  refine ⟨bound,size,?_,call⟩
  let dist := fun x : Option Nat × Nat × Bool => (BitVec.ofNat 64 (x.1.getD 0) - start).toNat
  obtain ⟨pos,order⟩ := gb10_sve_relative_order H matched host wb aligned view p hp hit ok first rest eq
  have all : (first :: rest).Pairwise (fun x y => dist x < dist y) := by
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mp order⟩
    intro x hx
    have zero : dist first = 0 := by unfold dist start; rw [BitVec.sub_self]; rfl
    rw [zero]
    exact (pos x hx).1
  rw [cut] at all
  intro va mem old
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,hk,idx⟩ := List.mem_range'.mp hi
  have gt : j < i := by omega
  have small : i < 2^64 := by omega
  obtain ⟨x,hx,addr⟩ := List.mem_map.mp old
  have prior : dist x ≤ j := by
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_of_lt ((List.pairwise_append.mp all).2.2 x h row (List.mem_cons_self ..))
    rw [List.mem_singleton] at h
    subst x
    exact Nat.le_refl _
  unfold dist at prior
  rw [addr] at prior
  dsimp only [Option.getD] at prior
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm start,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at prior
  exact Nat.not_lt_of_ge prior gt

end IsaWitness.Chip.GB10
end
