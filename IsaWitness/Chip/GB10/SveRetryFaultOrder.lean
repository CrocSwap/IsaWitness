/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.SveStoreNoRead
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Chip.GB10.SveNextFault
import all IsaWitness.Std.Forms.Sve.St1bBr.Access
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes SimdLength Leak
open scoped List
set_option autoImplicit false


section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_retry_fault_order {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBi.mask = st1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (later : (dataVATraceV3 (eventDelta s final)).length <
      (dataVATraceV3 (eventDelta s₂ final₂)).length)
    (again : final₂.regs.PSTATE.EL ≠ EL0) :
    let fault := fun (initial : State) (w : BitVec 32) (va : BitVec 64) =>
      ∃ drawn sF sX z u d byte, ReachExec initial sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z
    ∃ va next : BitVec 64, fault s (encode x) va ∧ fault s₂ (encode y) next ∧
      0 < (next - va).toNat ∧ (next - va).toNat ≤ 15 := by
  intro fault
  have index {enabled done rest : List Nat} {j : Nat} {α : Type} {rows : List α} {f : Nat → α}
      (cut : enabled = done ++ j :: rest) (tr : rows = done.map f) :
      enabled[rows.length]? = some j := by
    rw [tr,List.length_map,cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨i,dr,f,t,z,u,d,_,r,dec,_,call,_,_,cross⟩ := gb10_st1bBi_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂
    user size start mask pos
  obtain ⟨tail,eq⟩ := cross later
  let va := address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i
  have mem : (some va.toNat,1,true) ∈ dataVATraceV3 (eventDelta s₂ final₂) := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨done,j,rest,u₂,z₂,d₂,dr₂,f₂,t₂,r₂,dec₂,_,cut,tr,_,_,call₂⟩ :=
    gb10_st1bBi_next_fault H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ again (Nat.lt_trans pos later)
  have lim := sve_gb10_lanes matched₂ (St1bBi.width_valid y)
  rw [gb10_sve_length matched₂] at lim
  have dist := sve_next_distance (Bytes.base y.rn s₂.regs) (y.imm4.toInt * (St1bBi.lanes y 128))
    lim ⟨j :: rest,cut.symm⟩ tr (index cut tr) _ mem
  refine ⟨va,_,⟨dr,f,t,z,u,d,_,r,dec,call⟩,⟨dr₂,f₂,t₂,z₂,u₂,d₂,_,r₂,dec₂,call₂⟩,?_⟩
  simp only [Option.getD_some,BitVec.ofNat_toNat,BitVec.setWidth_eq] at dist
  exact dist
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_retry_fault_order {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBr.mask = st1bBr.value)
    (widthEq : width x = width y)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above : final₂.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (masks : ∀ i : Nat, i < lanes x 128 →
      Mask.active (pValue (pg x) 16 s.regs) (width x) i =
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length)
    (later : (dataVATraceV3 (eventDelta s₂ final₂)).length <
      (dataVATraceV3 (eventDelta s final)).length)
    (again : final.regs.PSTATE.EL ≠ EL0) :
    let fault := fun (initial : State) (w : BitVec 32) (va : BitVec 64) =>
      ∃ drawn sF sX z u d byte, ReachExec initial sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z
    ∃ va next : BitVec 64, fault s₂ (encode y) va ∧ fault s (encode x) next ∧
      0 < (next - va).toNat ∧ (next - va).toNat ≤ 15 := by
  intro fault
  have index {enabled done rest : List Nat} {j : Nat} {α : Type} {rows : List α} {f : Nat → α}
      (cut : enabled = done ++ j :: rest) (tr : rows = done.map f) :
      enabled[rows.length]? = some j := by
    rw [tr,List.length_map,cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨dr,f,t,z,u,_,va,d,byte,_,_,cross,_,r,dec,call⟩ := gb10_st1bBr_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂
    above start masks positive
  have mem := List.mem_of_getElem? (cross later)
  obtain ⟨j,done,rest,dr₂,f₂,t₂,z₂,u₂,d₂,byte₂,cut,_,_,_,tr,_,r₂,dec₂,_,call₂⟩ :=
    gb10_st1bBr_next_fault H matched host wb aligned view hit ok again (Nat.lt_trans positive later) x rfl
  have lim := sve_gb10_lanes matched (St1bBr.width_valid x)
  rw [gb10_sve_length matched] at lim
  have dist := sve_next_distance (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat
    lim ⟨j :: rest,cut.symm⟩ tr (index cut tr) _ mem
  refine ⟨va,_,⟨dr,f,t,z,u,d,_,r,dec,call⟩,⟨dr₂,f₂,t₂,z₂,u₂,d₂,_,r₂,dec₂,call₂⟩,?_⟩
  simp only [Option.getD_some,BitVec.ofNat_toNat,BitVec.setWidth_eq] at dist
  exact dist
end

end IsaWitness.Chip.GB10
end
