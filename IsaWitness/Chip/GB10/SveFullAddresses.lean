/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFullTrace
public import IsaWitness.Chip.GB10.Ld1bBiFullTrace
public import IsaWitness.Chip.GB10.St1bBrFullTrace
public import IsaWitness.Chip.GB10.St1bBiFullTrace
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
set_option maxRecDepth 16000
open Forms.Sve
theorem gb10_sve_full_addresses {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (dataVATraceV3 (eventDelta s final)).length = 16 →
    ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) =
      (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
  intro full
  have contiguous (base : BitVec 64) (off : Int) (wr : Bool)
      (trace : dataVATraceV3 (eventDelta s final) = (List.range' 0 16).map (fun i : Nat =>
         (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      ∃ (start : BitVec 64) (wr : Bool), dataVATraceV3 (eventDelta s final) =
        (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) := by
    refine ⟨Sail.BitVec.addInt base off,wr,?_⟩
    rw [trace]
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc]
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := by
    intro eq
    rw [eq] at full
    exact Nat.zero_ne_add_one 15 full
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨_,_,x,_,_,_,tr⟩ := gb10_ld1bBr_full_trace H matched aligned view host wb hit ok full
    exact contiguous (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat false tr
  · obtain ⟨_,_,x,_,_,tr⟩ := gb10_ld1bBi_full_trace H matched aligned view host wb hit ok full
    exact contiguous (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) false tr
  · obtain ⟨_,x,_,_,_,_,tr⟩ := gb10_st1bBr_full_trace H matched host wb aligned view hit ok full
    exact contiguous (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true tr
  · obtain ⟨_,_,x,_,_,_,tr⟩ := gb10_st1bBi_full_trace H matched aligned view host wb hit ok full
    exact contiguous (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) true tr

end IsaWitness.Chip.GB10
end
