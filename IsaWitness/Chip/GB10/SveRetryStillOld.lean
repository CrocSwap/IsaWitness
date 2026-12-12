/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
public import IsaWitness.Chip.GB10.SveStorePrefixMem
public import IsaWitness.Chip.GB10.SveTraceSpan
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

private theorem absent_projected {bad retry : List (Option Nat × Nat × Bool)}
    {start va : BitVec 64} {wr : Bool}
    (span : List.Sublist retry ((List.range' 0 16).map (fun i : Nat =>
      (some (start + BitVec.ofInt 64 i).toNat,1,wr))))
    (pre : retry <+: bad) (absent : some va.toNat ∉ bad.map Prod.fst) (n : Nat) :
    va ∉ (retry.take n).map (fun r => BitVec.ofNat 64 (r.1.getD 0)) := by
  intro seen
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp seen
  have hr := List.mem_of_mem_take mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset hr)
  simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact absent (List.mem_map.mpr ⟨_,pre.subset hr,by simp only [eq]⟩)

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_retry_still_old {real : Type} [SailReal real]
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
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let retry := dataVATraceV3 (eventDelta s final)
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    retry.length ≤ bad.length →
    ∃ drawn sF sX z u, ∃ (va : BitVec 64) (d : AccessDescriptor) (byte : BitVec 8),
      ReachExec s₂ sF sX drawn (encode y) ∧
      (__DecodeExecute (real := real) .__A64 (encode y) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ {α : Type} (old new : BitVec 64 → α) (n : Nat),
      let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
      let accesses := retry.map fun row => (row.2.2,project row.1,row.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      let target := project (some va.toNat)
      (if (true,target) ∈ bytes.take n then new target else old target) = old target := by
  intro retry bad shorter
  obtain ⟨drawn,sF,sX,z,u,_,va,d,byte,ext,pre,nextRow,absent,reach,dec,call⟩ :=
    gb10_st1bBr_retry_prefix H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks positive
  have shorterPrefix : retry <+: bad := by
    rw [List.take_append_of_le_length shorter] at ext
    exact List.prefix_iff_eq_take.mpr ext
  have p : (⟨st1bBrKey,st1bBr⟩ : Pattern model) ∈ patterns := by simp [patterns]
  obtain ⟨_,_,span⟩ := gb10_sve_trace_span H matched host wb aligned view _ p hit ok
  refine ⟨drawn,sF,sX,z,u,va,d,byte,reach,dec,call,?_⟩
  intro α old new n project accesses bytes target
  have same : target = va := by simp [target,project]
  rw [same]
  exact (gb10_sve_store_prefix_mem H matched host wb aligned view _ p hit ok (.inl rfl)
    project old new n va).2.2 (absent_projected span shorterPrefix absent n)

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_retry_still_old {real : Type} [SailReal real]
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
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let bad := dataVATraceV3 (eventDelta s final)
    retry.length ≤ bad.length →
    ∃ drawn sF sX z u, ∃ (va : BitVec 64) (d : AccessDescriptor) (byte : BitVec 8),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ {α : Type} (old new : BitVec 64 → α) (n : Nat),
      let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
      let accesses := retry.map fun row => (row.2.2,project row.1,row.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      let target := project (some va.toNat)
      (if (true,target) ∈ bytes.take n then new target else old target) = old target := by
  intro retry bad shorter
  obtain ⟨i,drawn,sF,sX,z,u,d,_,reach,dec,absent,call,ext,prefixRows,extra⟩ :=
    gb10_st1bBi_retry_prefix H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask pos
  let va := address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i
  have shorterPrefix : retry <+: bad := by
    rw [List.take_append_of_le_length shorter] at ext
    exact List.prefix_iff_eq_take.mpr ext
  have p : (⟨st1bBiKey,st1bBi⟩ : Pattern model) ∈ patterns := by simp [patterns]
  obtain ⟨_,_,span⟩ := gb10_sve_trace_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ _ p hit₂ ok₂
  refine ⟨drawn,sF,sX,z,u,va,d,_,reach,dec,call,?_⟩
  intro α old new n project accesses bytes target
  have same : target = va := by simp [target,project]
  rw [same]
  exact (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ _ p hit₂ ok₂ (.inr rfl)
    project old new n va).2.2 (absent_projected span shorterPrefix absent n)

end IsaWitness.Chip.GB10
end
