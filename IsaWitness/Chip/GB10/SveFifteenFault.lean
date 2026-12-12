/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFifteen
public import IsaWitness.Chip.GB10.Ld1bBiFifteen
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_fifteen_fault {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) =
      (List.range' 0 15).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
  intro above full
  have contiguous (base : BitVec 64) (off : Int) (wr : Bool)
      (trace : dataVATraceV3 (eventDelta s final) = (List.range' 0 15).map (fun i : Nat =>
         (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) =
        (List.range' 0 15).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
    refine ⟨Sail.BitVec.addInt base off,wr,?_⟩
    rw [trace]
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc]
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := by
    intro eq
    rw [eq] at full
    exact Nat.zero_ne_add_one 14 full
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word⟩ := Ld1bBr.encode_onto w hit
    obtain ⟨_,tr⟩ := gb10_ld1bBr_fifteen H matched aligned view host wb hit ok above x word full
    exact contiguous (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat false tr
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    obtain ⟨_,tr⟩ := gb10_ld1bBi_fifteen H matched host wb aligned view hit ok above full
    exact contiguous (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) false tr
  · obtain ⟨x,_,_,_,tr⟩ := gb10_st1bBr_fifteen H matched host wb aligned view hit ok above full
    exact contiguous (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true tr
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨_,_,tr⟩ := gb10_st1bBi_fifteen H matched host wb aligned view hit ok above full
    exact contiguous (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) true tr

end IsaWitness.Chip.GB10
end
