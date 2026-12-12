/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxAbortCut
public import IsaWitness.Chip.GB10.St1bBiLastCall
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrLastCall
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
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
theorem gb10_sve_max_abort_va {real : Type} [SailReal real]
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
      ∃ (start : BitVec 64) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State)
        (d : AccessDescriptor) (byte : BitVec 8),
        (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,true) ∧
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  intro project accesses bytes commit before newMem k changed above strict unique size diff
  obtain ⟨_,_,count,key⟩ := gb10_sve_max_abort_cut H matched host wb aligned view p hp hit ok
    project before newMem k changed above strict unique size diff
  have first (base : BitVec 64) (off : Int) (wr : Bool)
      (trace : dataVATraceV3 (eventDelta s final) = (List.range' 0 15).map (fun i : Nat =>
         (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      (dataVATraceV3 (eventDelta s final)).head? = some (some (Sail.BitVec.addInt base off).toNat,1,wr) := by
    rw [trace,List.range'_succ,List.map_cons,List.head?_cons]
    change some (some (Sail.BitVec.addInt base ((off + 0) * 1)).toNat,1,wr) = _
    rw [Int.add_zero,Int.mul_one]
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word,_,_,tr⟩ := gb10_st1bBr_fifteen H matched host wb aligned view hit ok above count
    obtain ⟨dr,f,t,z,u,d,b,r,dec,_,call⟩ := gb10_st1bBr_last_call H matched host wb aligned view hit ok above count x word
    exact ⟨_,dr,f,t,z,u,d,b,first (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true tr,
      r,dec,call⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨_,_,tr⟩ := gb10_st1bBi_fifteen H matched host wb aligned view hit ok above count
    obtain ⟨dr,f,t,z,u,d,r,dec,_,_,call⟩ := gb10_st1bBi_last_call H matched host wb aligned view hit ok above count
    exact ⟨_,dr,f,t,z,u,d,_,first (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) true tr,
      r,dec,call⟩

end IsaWitness.Chip.GB10
end
