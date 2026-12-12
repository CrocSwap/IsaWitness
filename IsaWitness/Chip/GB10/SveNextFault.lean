/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextDistance
public import IsaWitness.Chip.GB10.SveStrictPrefix
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
import all IsaWitness.Std.Forms.Sve.St1bBr.Access
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrNextFault
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.Ld1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.Ld1bBrNextFault
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public import IsaWitness.Chip.GB10.SveDataObserved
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
theorem gb10_sve_next_fault {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    ∃ va : BitVec 64, some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      (∀ row ∈ dataVATraceV3 (eventDelta s final),
        let d := (va - BitVec.ofNat 64 (row.1.getD 0)).toNat
        0 < d ∧ d ≤ 15) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above pos
  have index {enabled done rest : List Nat} {j : Nat} {α : Type} {rows : List α} {f : Nat → α}
      (cut : enabled = done ++ j :: rest) (tr : rows = done.map f) :
      enabled[rows.length]? = some j := by
    rw [tr,List.length_map,cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := List.ne_nil_of_length_pos pos
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word⟩ := Ld1bBr.encode_onto w hit
    obtain ⟨j,done,rest,dr,f,t,z,u,ex,d,cut,_,_,_,tr,missing,r,dec,_,call⟩ :=
      gb10_ld1bBr_next_fault H matched aligned view host wb hit ok above pos x word
    refine ⟨_,missing,?_,dr,f,t,z,u,ex,d,r,dec,.inl call⟩
    exact sve_next_distance (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat
      (Nat.le_refl 16) ⟨j :: rest,cut.symm⟩ tr (index cut tr)
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    obtain ⟨j,dr,f,t,z,u,d,atJ,missing,r,dec,call⟩ :=
      gb10_ld1bBi_next_fault H matched host wb aligned view hit ok above pos
    obtain ⟨done,pre,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
    refine ⟨_,missing,?_,dr,f,t,z,u,_,d,r,dec,.inl call⟩
    exact sve_next_distance (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) (Nat.le_refl 16) pre tr atJ
  · obtain ⟨x,word⟩ := St1bBr.encode_onto w hit
    obtain ⟨j,done,rest,dr,f,t,z,u,d,byte,cut,_,_,_,tr,missing,r,dec,_,call⟩ :=
      gb10_st1bBr_next_fault H matched host wb aligned view hit ok above pos x word
    refine ⟨_,missing,?_,dr,f,t,z,u,_,d,r,dec,.inr ⟨byte,call⟩⟩
    have lim := sve_gb10_lanes matched (St1bBr.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact sve_next_distance (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat
      lim ⟨j :: rest,cut.symm⟩ tr (index cut tr)
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨done,j,rest,u,z,d,dr,f,t,r,dec,_,cut,tr,missing,_,call⟩ :=
      gb10_st1bBi_next_fault H matched host wb aligned view hit ok above pos
    refine ⟨_,missing,?_,dr,f,t,z,u,_,d,r,dec,.inr ⟨_,call⟩⟩
    have lim := sve_gb10_lanes matched (St1bBi.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact sve_next_distance (Bytes.base x.rn s.regs) (x.imm4.toInt * (St1bBi.lanes x 128))
      lim ⟨j :: rest,cut.symm⟩ tr (index cut tr)

end IsaWitness.Chip.GB10
end
