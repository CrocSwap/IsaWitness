/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortProbeLoss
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
theorem gb10_sve_peer_last_loss {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    ∀ project project₂ : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project₂ row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      final₂.regs.PSTATE.EL ≠ EL0 →
      lost.length = 15 →
      ∃ (start : BitVec 64) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State)
        (d : AccessDescriptor) (byte : BitVec 8),
        (dataVATraceV3 (eventDelta s₂ final₂)).head? = some (some start.toNat,1,true) ∧
        ReachExec s₂ sF sX drawn w₂ ∧
        (__DecodeExecute (real := real) .__A64 w₂ : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden above full
  obtain ⟨_,_,count,both⟩ := (gb10_sve_abort_probe_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden above).2 full
  obtain ⟨va,h⟩ := List.exists_mem_of_ne_nil lost (List.ne_nil_of_length_pos (by omega))
  have mem : (true,va) ∈ bytes₂ := List.mem_of_mem_take (both va h).2
  have eq : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun row => (row.2.2,project₂ row.1)) :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
      (fun xs k => xs.take k) (fun k => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) n).2.1
  rw [eq] at mem
  obtain ⟨row,hr,e⟩ := List.mem_map.mp mem
  obtain ⟨_,wr,er,key⟩ := (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 row hr
  have isWrite : wr = true := by rw [er] at e; exact congrArg Prod.fst e
  subst wr
  have first (base : BitVec 64) (off : Int) (wr : Bool)
      (trace : dataVATraceV3 (eventDelta s₂ final₂) = (List.range' 0 15).map (fun i : Nat =>
         (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      (dataVATraceV3 (eventDelta s₂ final₂)).head? = some (some (Sail.BitVec.addInt base off).toNat,1,wr) := by
    rw [trace,List.range'_succ,List.map_cons,List.head?_cons]
    change some (some (Sail.BitVec.addInt base ((off + 0) * 1)).toNat,1,wr) = _
    rw [Int.add_zero,Int.mul_one]
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp₂
  rcases hp₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word,_,_,tr⟩ := gb10_st1bBr_fifteen H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count
    obtain ⟨dr,f,t,z,u,d,b,r,dec,_,call⟩ := gb10_st1bBr_last_call H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count x word
    exact ⟨_,dr,f,t,z,u,d,b,first (Bytes.base x.rn s₂.regs) (St1bBr.offset x.rm s₂.regs).toNat true tr,
      r,dec,call⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w₂ hit₂
    obtain ⟨_,_,tr⟩ := gb10_st1bBi_fifteen H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count
    obtain ⟨dr,f,t,z,u,d,r,dec,_,_,call⟩ := gb10_st1bBi_last_call H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count
    exact ⟨_,dr,f,t,z,u,d,_,first (Bytes.base x.rn s₂.regs) (x.imm4.toInt * 16) true tr,
      r,dec,call⟩

end IsaWitness.Chip.GB10
end
