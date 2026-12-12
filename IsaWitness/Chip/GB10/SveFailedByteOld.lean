/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.St1bBiNextFault
public import IsaWitness.Chip.GB10.St1bBrNextFault
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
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
theorem gb10_sve_failed_byte_old {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let oldAt := fun va : BitVec 64 => ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat),
      (if (true,va) ∈ bytes.take k then newMem va else before va) = before va
    (rows = [] ∧ ∀ va, oldAt va) ∨
      ∃ (va : BitVec 64) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State)
        (d : AccessDescriptor) (byte : BitVec 8),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
        some va.toNat ∉ rows.map Prod.fst ∧ oldAt va := by
  intro above write rows project accesses bytes oldAt
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) 0).2.1
  by_cases empty : rows = []
  · left
    exact ⟨empty,fun va before newMem k => by simp [flat,empty]⟩
  have pos : 0 < (dataVATraceV3 (eventDelta s final)).length := by
    obtain ⟨_,mem⟩ := List.exists_mem_of_ne_nil _ empty
    exact List.length_pos_of_mem mem
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have old (va : BitVec 64) (missing : some va.toNat ∉ rows.map Prod.fst) : oldAt va := by
    intro before newMem k
    apply ite_eq_right
    intro seen
    have mem := List.take_subset k bytes seen
    rw [flat] at mem
    obtain ⟨row,hr,eq⟩ := List.mem_map.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset hr)
    have addr : project (some (start + BitVec.ofInt 64 i).toNat) = va := (Prod.mk.inj eq).2
    simp only [project,Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq] at addr
    exact missing (List.mem_map.mpr ⟨_,hr,by simp only [addr]⟩)
  right
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert write; decide +kernel
  · exfalso; revert write; decide +kernel
  · exfalso; revert write; decide +kernel
  · exfalso; revert write; decide +kernel
  · exfalso; revert write; decide +kernel
  · exfalso; revert write; decide +kernel
  · obtain ⟨x,word⟩ := St1bBr.encode_onto w hit
    obtain ⟨j,done,rest,dr,f,t,z,u,d,byte,cut,_,_,_,tr,missing,r,dec,_,call⟩ :=
      gb10_st1bBr_next_fault H matched host wb aligned view hit ok above pos x word
    exact ⟨_,dr,f,t,z,u,d,byte,r,dec,call,missing,old _ missing⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨done,j,rest,u,z,d,dr,f,t,r,dec,_,cut,tr,missing,_,call⟩ :=
      gb10_st1bBi_next_fault H matched host wb aligned view hit ok above pos
    exact ⟨_,dr,f,t,z,u,d,_,r,dec,call,missing,old _ missing⟩

end IsaWitness.Chip.GB10
end
