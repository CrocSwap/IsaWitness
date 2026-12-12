/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveEqualRetry
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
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
theorem gb10_st1bBr_stall_invisible {real : Type} [SailReal real]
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
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) :
    let retry := dataVATraceV3 (eventDelta s final)
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    bad.length = retry.length →
    final.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    let other := (List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i
    bad = retry ∧
    ∃ (i : Nat) (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8),
      (enabled.drop bad.length).head? = some i ∧ (other.drop retry.length).head? = some i ∧
      address (Bytes.base x.rn s.regs,offset x.rm s.regs) i = va ∧ address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) i = va ∧
      Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ( ))) t ∧
      some va.toNat ∉ retry.map Prod.fst ∧
      ∀ (project : Option Nat → BitVec 64) (k : Nat),
      let obs := fun rows : List (Option Nat × Nat × Bool) =>
        (rows.take k).map fun r => (r.2.2,project r.1,r.2.1)
      obs bad = obs retry ∧
      ∀ (old first second : BitVec 64 → BitVec 8),
      let target := project (some va.toNat)
      let copy := fun (payload : BitVec 64 → BitVec 8) (rows : List (Option Nat × Nat × Bool)) va =>
        if va ∈ ((rows.take k).map fun r => project r.1) then payload va else old va
      (∀ r ∈ retry, project r.1 ≠ target) →
      (∀ a, a ≠ target → first a = second a) →
      copy first bad = copy second retry ∧ copy first bad target = old target := by
  intro retry bad count failed positive enabled other
  have equalRows : bad = retry :=
    (gb10_st1bBr_equal_retry H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks count).1
  have later : 0 < retry.length := by omega
  have same : enabled = ((List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) := by
    have lanesEq : lanes x 128 = lanes y 128 := by unfold lanes; rw [widthEq]
    rw [← lanesEq]
    exact List.filter_congr fun i hi => masks i (by simpa using hi)
  have addr (i : Nat) : address (Bytes.base x.rn s.regs,offset x.rm s.regs) (Int.ofNat i) =
      address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) (Int.ofNat i) := by
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) (((offset x.rm s.regs).toNat + (i : Int)) * 1) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (((offset y.rm s₂.regs).toNat + (i : Int)) * 1)
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc] at start ⊢
    rw [start]
  obtain ⟨i,_,_,_,_,_,z,u,d,b₁,_,hi,_,_,_,missing,_,_,_,call⟩ :=
    gb10_st1bBr_next_fault H matched host wb aligned view hit ok failed later x rfl
  obtain ⟨j,_,_,_,_,_,t,v,e,b₂,_,hj,_,_,_,_,_,_,_,call₂⟩ :=
    gb10_st1bBr_next_fault H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above positive y rfl
  change (enabled.drop retry.length).head? = some i at hi
  change (other.drop bad.length).head? = some j at hj
  change enabled = other at same
  rw [count,← same,hi] at hj
  obtain rfl := Option.some.inj hj
  rw [← addr i] at call₂
  refine ⟨equalRows,i,_,u,z,v,t,d,e,b₁,b₂,by rwa [count],by rwa [← same],rfl,(addr i).symm,call,call₂,?_,?_⟩
  · first | exact missing | rw [← equalRows]; exact missing
  intro project k obs
  refine ⟨by rw [equalRows],?_⟩
  intro old first second target copy separate agree
  rw [equalRows]
  have absent : target ∉ ((retry.take k).map fun r => project r.1) := by
    intro h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    exact separate r (List.mem_of_mem_take hr) eq
  refine ⟨?_,ite_eq_right absent⟩
  funext a
  by_cases eq : a = target
  · simp only [copy,eq,ite_eq_right absent]
  · simp [copy,agree a eq]

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_stall_invisible {real : Type} [SailReal real]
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
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) :
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let bad := dataVATraceV3 (eventDelta s final)
    bad.length = retry.length →
    final₂.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    let other := (List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i
    bad = retry ∧
    ∃ (i : Nat) (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8),
      (enabled.drop bad.length).head? = some i ∧ (other.drop retry.length).head? = some i ∧
      address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i = va ∧ address y.imm4.toInt (lanes y 128) (Bytes.base y.rn s₂.regs) i = va ∧
      Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ( ))) t ∧
      some va.toNat ∉ retry.map Prod.fst ∧
      ∀ (project : Option Nat → BitVec 64) (k : Nat),
      let obs := fun rows : List (Option Nat × Nat × Bool) =>
        (rows.take k).map fun r => (r.2.2,project r.1,r.2.1)
      obs bad = obs retry ∧
      ∀ (old first second : BitVec 64 → BitVec 8),
      let target := project (some va.toNat)
      let copy := fun (payload : BitVec 64 → BitVec 8) (rows : List (Option Nat × Nat × Bool)) va =>
        if va ∈ ((rows.take k).map fun r => project r.1) then payload va else old va
      (∀ r ∈ retry, project r.1 ≠ target) →
      (∀ a, a ≠ target → first a = second a) →
      copy first bad = copy second retry ∧ copy first bad target = old target := by
  intro retry bad count failed positive enabled other
  have equalRows : bad = retry :=
    (gb10_st1bBi_equal_retry H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask count).1
  have later : 0 < retry.length := by omega
  have same : ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i) =
      ((List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) := by
    rw [← size]
    apply List.filter_congr
    intro i hi
    apply mask
    obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp hi
    simpa using bound
  have addr (i : Nat) : address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i = address y.imm4.toInt (lanes y 128) (Bytes.base y.rn s₂.regs) i := by
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) ((x.imm4.toInt * lanes x 128 + i) * 1) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) ((y.imm4.toInt * lanes y 128 + i) * 1)
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc] at start ⊢
    rw [start]
  obtain ⟨xs,i,rs,u,z,d,_,_,_,_,_,_,cut,tr,missing,_,call⟩ :=
    gb10_st1bBi_next_fault H matched host wb aligned view hit ok user positive
  obtain ⟨ys,j,ss,v,t,e,_,_,_,_,_,_,cut₂,tr₂,_,_,call₂⟩ :=
    gb10_st1bBi_next_fault H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ failed later
  change enabled = other at same
  change enabled = xs ++ i :: rs at cut
  change other = ys ++ j :: ss at cut₂
  have hi : (enabled.drop bad.length).head? = some i := by
    unfold bad
    rw [cut,tr,List.length_map,List.drop_left,List.head?_cons]
  have hj : (other.drop retry.length).head? = some j := by
    unfold retry
    rw [cut₂,tr₂,List.length_map,List.drop_left,List.head?_cons]
  rw [← count,← same,hi] at hj
  obtain rfl := Option.some.inj hj
  rw [← addr i] at call₂
  refine ⟨equalRows,i,_,u,z,v,t,d,e,_,_,hi,by rwa [← count,← same],rfl,(addr i).symm,call,call₂,?_,?_⟩
  · first | exact missing | rw [← equalRows]; exact missing
  intro project k obs
  refine ⟨by rw [equalRows],?_⟩
  intro old first second target copy separate agree
  rw [equalRows]
  have absent : target ∉ ((retry.take k).map fun r => project r.1) := by
    intro h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    exact separate r (List.mem_of_mem_take hr) eq
  refine ⟨?_,ite_eq_right absent⟩
  funext a
  by_cases eq : a = target
  · simp only [copy,eq,ite_eq_right absent]
  · simp [copy,agree a eq]

end IsaWitness.Chip.GB10
end
