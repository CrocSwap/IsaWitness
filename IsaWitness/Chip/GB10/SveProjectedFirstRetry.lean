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


theorem sve_projected_first_retry (rows : List (Option Nat × Nat × Bool))
    (project : Option Nat → BitVec 64) (k : Nat) (va : BitVec 64)
    (cross : rows[k]? = some (some va.toNat,1,true)) :
    let xs := rows.map fun r => project r.1
    xs.Nodup → xs[k]? = some (project (some va.toNat)) ∧
      ∀ n, project (some va.toNat) ∈ xs.take n ↔ k < n := by
  intro xs nd
  have atK : xs[k]? = some (project (some va.toNat)) := by
    unfold xs
    rw [List.getElem?_map,cross]
    rfl
  refine ⟨atK,?_⟩
  obtain ⟨hk,e⟩ := List.getElem?_eq_some_iff.mp atK
  have miss : project (some va.toNat) ∉ xs.take k := by
    have dis := (List.pairwise_append.mp (show (xs.take k ++ xs.drop k).Nodup by
      rw [List.take_append_drop]; exact nd)).2.2
    rw [List.drop_eq_getElem_cons hk,e] at dis
    exact fun h => dis _ h _ List.mem_cons_self rfl
  intro n
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    have small : (xs.take k).take n = xs.take n := by rw [List.take_take,Nat.min_eq_left le]
    rw [← small] at h
    exact miss (List.mem_of_mem_take h)
  · intro lt
    apply List.mem_of_getElem? (i := k)
    rw [List.getElem?_take,ite_eq_left lt,atK]


section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_projected_first_retry {real : Type} [SailReal real]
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
    (project : Option Nat → BitVec 64) :
    let fault := fun (initial : State) (w : BitVec 32) (va : BitVec 64) =>
      ∃ drawn sF sX z u d byte, ReachExec initial sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z
    let k := (dataVATraceV3 (eventDelta s final)).length
    let xs := (dataVATraceV3 (eventDelta s₂ final₂)).map fun r => project r.1
    xs.Nodup → ∃ va : BitVec 64, fault s (encode x) va ∧
      xs[k]? = some (project (some va.toNat)) ∧
      ∀ n, project (some va.toNat) ∈ xs.take n ↔ k < n := by
  intro fault k xs nd
  obtain ⟨i,dr,f,t,z,u,d,_,r,dec,_,call,_,_,cross⟩ := gb10_st1bBi_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂
    user size start mask pos
  obtain ⟨tail,eq⟩ := cross later
  let va := address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i
  refine ⟨va,⟨dr,f,t,z,u,d,_,r,dec,call⟩,?_⟩
  apply sve_projected_first_retry _ project k va _ nd
  unfold k
  rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_projected_first_retry {real : Type} [SailReal real]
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
    (project : Option Nat → BitVec 64) :
    let fault := fun (initial : State) (w : BitVec 32) (va : BitVec 64) =>
      ∃ drawn sF sX z u d byte, ReachExec initial sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z
    let k := (dataVATraceV3 (eventDelta s₂ final₂)).length
    let xs := (dataVATraceV3 (eventDelta s final)).map fun r => project r.1
    xs.Nodup → ∃ va : BitVec 64, fault s₂ (encode y) va ∧
      xs[k]? = some (project (some va.toNat)) ∧
      ∀ n, project (some va.toNat) ∈ xs.take n ↔ k < n := by
  intro fault k xs nd
  obtain ⟨dr,f,t,z,u,_,va,d,byte,_,_,cross,_,r,dec,call⟩ := gb10_st1bBr_retry_prefix
    H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂
    above start masks positive
  refine ⟨va,⟨dr,f,t,z,u,d,_,r,dec,call⟩,?_⟩
  exact sve_projected_first_retry _ project k va (cross later) nd
end

end IsaWitness.Chip.GB10
end
