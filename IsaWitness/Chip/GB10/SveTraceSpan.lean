/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.SvePrefixOrder
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.Ld1bBrEqualFault
public import IsaWitness.Chip.GB10.SveStrictPrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Access
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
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
theorem gb10_sve_trace_span {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) <+
      (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
  by_cases empty : dataVATraceV3 (eventDelta s final) = []
  · exact ⟨0,false,by rw [empty]; exact List.nil_sublist _⟩
  have span (base : BitVec 64) (off : Int) (wr : Bool) {n : Nat} {enabled : Nat → Bool}
      {done : List Nat} (bound : n ≤ 16) (prefixRows : done <+: (List.range' 0 n).filter enabled)
      (trace : dataVATraceV3 (eventDelta s final) = done.map (fun i : Nat =>
        (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) <+
        (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
    have sub : done <+ List.range' 0 16 :=
      (prefixRows.sublist.trans List.filter_sublist).trans (List.range'_sublist_right.mpr bound)
    refine ⟨Sail.BitVec.addInt base off,wr,?_⟩
    rw [trace]
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc]
    exact sub.map _
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,rfl⟩ := Ld1bBr.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_ld1bBr_completed_prefix H matched host wb aligned view hit ok
    exact span (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat false (Nat.le_refl 16) pre tr
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
    exact span (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) false (Nat.le_refl 16) pre tr
  · obtain ⟨x,rfl⟩ := St1bBr.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_st1bBr_completed_prefix H matched host wb aligned view hit ok
    have lim := sve_gb10_lanes matched (St1bBr.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact span (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true lim pre tr
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
    have lim := sve_gb10_lanes matched (St1bBi.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact span (Bytes.base x.rn s.regs) (x.imm4.toInt * (St1bBi.lanes x 128)) true lim pre tr

end IsaWitness.Chip.GB10
end
