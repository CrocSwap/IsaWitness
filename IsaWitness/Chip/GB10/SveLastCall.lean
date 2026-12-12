/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiLastCall
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrLastCall
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.Ld1bBiLastCall
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.Ld1bBrLastCall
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
theorem gb10_sve_last_call {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    ∃ (start : BitVec 64) (wr : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read (start + 15#64) 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above count
  have first (base : BitVec 64) (off : Int) (wr : Bool)
      (trace : dataVATraceV3 (eventDelta s final) = (List.range' 0 15).map (fun i : Nat =>
         (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      (dataVATraceV3 (eventDelta s final)).head? = some (some (Sail.BitVec.addInt base off).toNat,1,wr) := by
    rw [trace,List.range'_succ,List.map_cons,List.head?_cons]
    change some (some (Sail.BitVec.addInt base ((off + 0) * 1)).toNat,1,wr) = _
    rw [Int.add_zero,Int.mul_one]
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := by
    intro eq
    rw [eq] at count
    exact Nat.zero_ne_add_one 14 count
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word⟩ := Ld1bBr.encode_onto w hit
    obtain ⟨_,tr⟩ := gb10_ld1bBr_fifteen H matched aligned view host wb hit ok above x word count
    obtain ⟨dr,f,t,z,u,ex,d,r,dec,_,call⟩ := gb10_ld1bBr_last_call H matched aligned view host wb hit ok above count x word
    exact ⟨_,_,first (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat false tr,
      dr,f,t,z,u,ex,d,r,dec,.inl call⟩
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    obtain ⟨_,tr⟩ := gb10_ld1bBi_fifteen H matched host wb aligned view hit ok above count
    obtain ⟨dr,f,t,z,u,d,r,dec,call⟩ := gb10_ld1bBi_last_call H matched host wb aligned view hit ok above count
    refine ⟨_,_,first (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) false tr,
      dr,f,t,z,u,_,d,r,dec,.inl ?_⟩
    have addr : Ld1bBi.address x.imm4.toInt 16 (Bytes.base x.rn s.regs) 15 =
        Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) + 15#64 := by
      change Sail.BitVec.addInt _ ((x.imm4.toInt * 16 + 15) * 1) = _
      rw [Int.mul_one]
      simp only [Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc]
      rfl
    rw [← addr]
    exact call
  · obtain ⟨x,word,_,_,tr⟩ := gb10_st1bBr_fifteen H matched host wb aligned view hit ok above count
    obtain ⟨dr,f,t,z,u,d,b,r,dec,_,call⟩ := gb10_st1bBr_last_call H matched host wb aligned view hit ok above count x word
    exact ⟨_,_,first (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true tr,
      dr,f,t,z,u,_,d,r,dec,.inr ⟨b,call⟩⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨_,_,tr⟩ := gb10_st1bBi_fifteen H matched host wb aligned view hit ok above count
    obtain ⟨dr,f,t,z,u,d,r,dec,_,_,call⟩ := gb10_st1bBi_last_call H matched host wb aligned view hit ok above count
    exact ⟨_,_,first (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) true tr,
      dr,f,t,z,u,_,d,r,dec,.inr ⟨_,call⟩⟩

end IsaWitness.Chip.GB10
end
