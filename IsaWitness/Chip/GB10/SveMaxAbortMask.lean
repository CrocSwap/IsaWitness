/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxAbortCut
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
open Forms.Sve
theorem gb10_sve_max_abort_mask {real : Type} [SailReal real]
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
    ∀ before newMem k (changed : List (BitVec 64)), final.regs.PSTATE.EL ≠ EL0 → k < bytes.length →
      changed.Nodup → changed.length = 14 →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      (∃ x : St1bBr.Fields, St1bBr.encode x = w ∧ St1bBr.lanes x 128 = 16 ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (St1bBr.pg x) 16 s.regs) (St1bBr.width x) i = true) ∨
      (∃ x : St1bBi.Fields, St1bBi.encode x = w ∧ St1bBi.lanes x 128 = 16 ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (St1bBi.pg x) 16 s.regs) (St1bBi.width x) i = true) := by
  intro project accesses bytes commit before newMem k changed above strict unique count diff
  obtain ⟨_,_,full,key⟩ := gb10_sve_max_abort_cut H matched host wb aligned view p hp hit ok
    project before newMem k changed above strict unique count diff
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word,lanes,bits,_⟩ := gb10_st1bBr_fifteen H matched host wb aligned view hit ok above full
    exact .inl ⟨x,word,lanes,bits⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨lanes,bits,_⟩ := gb10_st1bBi_fifteen H matched host wb aligned view hit ok above full
    exact .inr ⟨x,rfl,lanes,bits⟩

end IsaWitness.Chip.GB10
end
