/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextDistance
public import IsaWitness.Chip.GB10.SveStrictPrefix
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
import all IsaWitness.Std.Forms.Sve.St1bBr.Access
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrNextFault
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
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
theorem gb10_sve_store_next_va {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s final),
        let dist := (va - BitVec.ofNat 64 (row.1.getD 0)).toNat
        0 < dist ∧ dist ≤ 15 := by
  intro above pos key
  have index {enabled done rest : List Nat} {j : Nat} {α : Type} {rows : List α} {f : Nat → α}
      (cut : enabled = done ++ j :: rest) (tr : rows = done.map f) :
      enabled[rows.length]? = some j := by
    rw [tr,List.length_map,cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word⟩ := St1bBr.encode_onto w hit
    obtain ⟨j,done,rest,dr,f,t,z,u,d,byte,cut,_,_,_,tr,missing,r,dec,_,call⟩ :=
      gb10_st1bBr_next_fault H matched host wb aligned view hit ok above pos x word
    refine ⟨_,u,z,d,_,call,missing,?_⟩
    have lim := sve_gb10_lanes matched (St1bBr.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact sve_next_distance (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat
      lim ⟨j :: rest,cut.symm⟩ tr (index cut tr)
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨done,j,rest,u,z,d,dr,f,t,r,dec,_,cut,tr,missing,_,call⟩ :=
      gb10_st1bBi_next_fault H matched host wb aligned view hit ok above pos
    refine ⟨_,u,z,d,_,call,missing,?_⟩
    have lim := sve_gb10_lanes matched (St1bBi.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact sve_next_distance (Bytes.base x.rn s.regs) (x.imm4.toInt * (St1bBi.lanes x 128))
      lim ⟨j :: rest,cut.symm⟩ tr (index cut tr)

end IsaWitness.Chip.GB10
end
