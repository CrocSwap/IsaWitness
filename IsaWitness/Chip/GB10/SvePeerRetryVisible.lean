/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRetryProbe
public import IsaWitness.Chip.GB10.SveRetryProbeIff
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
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

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_peer_retry_visible {real : Type} [SailReal real]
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
    bad.length < retry.length →
    ∃ drawn sF sX z u, ∃ (va : BitVec 64) (d : AccessDescriptor) (byte : BitVec 8),
      ReachExec s₂ sF sX drawn (encode y) ∧
      (__DecodeExecute (real := real) .__A64 (encode y) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
      let flat := fun rs : List (Option Nat × Nat × Bool) =>
        (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun j => (a.1,a.2.1 + BitVec.ofNat 64 j)
      let copy := fun rs n (mem payload : BitVec 64 → BitVec 8) (a : BitVec 64) =>
        if (true,a) ∈ (flat rs).take n then payload a else mem a
      ∀ (low high first second : BitVec 64 → BitVec 8), low va ≠ high va →
      ∀ n, let after := fun mem => copy retry n (copy bad bad.length mem first) second
           after low va = after high va ↔ bad.length < n := by
  intro retry bad longer
  obtain ⟨drawn,sF,sX,z,u,va,d,byte,reach,dec,call,probe⟩ :=
    gb10_st1bBr_retry_probe H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks positive longer
  refine ⟨drawn,sF,sX,z,u,va,d,byte,reach,dec,call,?_⟩
  intro project flat copy low high first second diff n after
  obtain ⟨old,later⟩ := probe (fun _ => 0) 1 (by decide)
  have miss : (true,va) ∉ (flat bad).take bad.length := by
    intro h
    change (if (true,va) ∈ (flat bad).take bad.length then
      (if va = va then 1#8 else 0#8) else 0#8) = 0#8 at old
    simp [h] at old
  by_cases le : n ≤ bad.length
  · have small : (true,va) ∉ (flat bad).take n :=
      fun h => miss ((List.take_prefix_take_left le).subset h)
    have eq := congrFun ((gb10_st1bBr_retry_probe_iff H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks positive longer n).mpr le) va
    change (if (true,va) ∈ (flat bad).take n then 1#8 else 0#8) =
      (if (true,va) ∈ (flat retry).take n then 1#8 else 0#8) at eq
    have absent : (true,va) ∉ (flat retry).take n := by
      intro h
      simp [small,h] at eq
    simp [after,copy,miss,absent,diff,Nat.not_lt.mpr le]
  · have lt := Nat.lt_of_not_ge le
    have eq := (later n lt).1
    change (if (true,va) ∈ (flat retry).take n then
      (if va = va then 1#8 else 0#8) else 0#8) = 1#8 at eq
    have seen : (true,va) ∈ (flat retry).take n := by
      apply Classical.byContradiction
      intro h
      simp [h] at eq
    simp [after,copy,seen,lt]

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_peer_retry_visible {real : Type} [SailReal real]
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
    bad.length < retry.length →
    ∃ drawn sF sX z u, ∃ (va : BitVec 64) (d : AccessDescriptor) (byte : BitVec 8),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
      let flat := fun rs : List (Option Nat × Nat × Bool) =>
        (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun j => (a.1,a.2.1 + BitVec.ofNat 64 j)
      let copy := fun rs n (mem payload : BitVec 64 → BitVec 8) (a : BitVec 64) =>
        if (true,a) ∈ (flat rs).take n then payload a else mem a
      ∀ (low high first second : BitVec 64 → BitVec 8), low va ≠ high va →
      ∀ n, let after := fun mem => copy retry n (copy bad bad.length mem first) second
           after low va = after high va ↔ bad.length < n := by
  intro retry bad longer
  obtain ⟨drawn,sF,sX,z,u,va,d,byte,reach,dec,call,probe⟩ :=
    gb10_st1bBi_retry_probe H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask pos longer
  refine ⟨drawn,sF,sX,z,u,va,d,byte,reach,dec,call,?_⟩
  intro project flat copy low high first second diff n after
  obtain ⟨old,later⟩ := probe (fun _ => 0) 1 (by decide)
  have miss : (true,va) ∉ (flat bad).take bad.length := by
    intro h
    change (if (true,va) ∈ (flat bad).take bad.length then
      (if va = va then 1#8 else 0#8) else 0#8) = 0#8 at old
    simp [h] at old
  by_cases le : n ≤ bad.length
  · have small : (true,va) ∉ (flat bad).take n :=
      fun h => miss ((List.take_prefix_take_left le).subset h)
    have eq := congrFun ((gb10_st1bBi_retry_probe_iff H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask pos longer n).mpr le) va
    change (if (true,va) ∈ (flat bad).take n then 1#8 else 0#8) =
      (if (true,va) ∈ (flat retry).take n then 1#8 else 0#8) at eq
    have absent : (true,va) ∉ (flat retry).take n := by
      intro h
      simp [small,h] at eq
    simp [after,copy,miss,absent,diff,Nat.not_lt.mpr le]
  · have lt := Nat.lt_of_not_ge le
    have eq := (later n lt).1
    change (if (true,va) ∈ (flat retry).take n then
      (if va = va then 1#8 else 0#8) else 0#8) = 1#8 at eq
    have seen : (true,va) ∈ (flat retry).take n := by
      apply Classical.byContradiction
      intro h
      simp [h] at eq
    simp [after,copy,seen,lt]

end IsaWitness.Chip.GB10
end
