/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRepeatedFault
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


theorem sve_drop_lane_unique (xs : List Nat) (nd : xs.Nodup) (m n i : Nat)
    (a : (xs.drop m).head? = some i) (b : (xs.drop n).head? = some i) : m = n := by
  induction xs generalizing m n with
  | nil => simp at a
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases m <;> cases n
    · rfl
    · simp only [List.drop_zero,List.head?_cons,Option.some.injEq] at a
      subst i
      rw [List.drop_succ_cons] at b
      exact (absent (List.mem_of_mem_drop (List.mem_of_head? b))).elim
    · simp only [List.drop_zero,List.head?_cons,Option.some.injEq] at b
      subst i
      rw [List.drop_succ_cons] at a
      exact (absent (List.mem_of_mem_drop (List.mem_of_head? a))).elim
    · rw [List.drop_succ_cons] at a b
      exact congrArg Nat.succ (ih tail _ _ a b)

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_repeat_distance {real : Type} [SailReal real]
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
    final.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    ∀ i, (enabled.drop bad.length).head? = some i →
      (enabled.drop retry.length).head? = some i →
      let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
      ∃ (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8)
          (last last₂ : Option Nat × Nat × Bool),
        Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ())) t ∧
        bad.getLast? = some last ∧ retry.getLast? = some last₂ ∧
        (va - addr last).toNat = (va - addr last₂).toNat := by
  intro retry bad failed positive enabled i first second addr
  have nd : enabled.Nodup := List.filter_sublist.nodup List.nodup_range'
  have count := sve_drop_lane_unique enabled nd _ _ i first second
  obtain ⟨eq,j,va,u,z,v,t,d,e,b₁,b₂,hj,_,_,_,call,call₂⟩ :=
    gb10_st1bBr_repeated_fault H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂
      aligned₂ view₂ hit₂ widthEq ok₂ above start masks count failed positive
  have atLane : i = j := Option.some.inj (first.symm.trans hj)
  subst j
  have ne := List.ne_nil_of_length_pos positive
  obtain ⟨last,lastEq⟩ : ∃ last, bad.getLast? = some last := by
    cases e : bad.getLast? with
    | none => simp at e; exact (ne e).elim
    | some x => exact ⟨x,rfl⟩
  change bad = retry at eq
  exact ⟨va,u,z,v,t,d,e,b₁,b₂,last,last,call,call₂,lastEq,by rw [← eq]; exact lastEq,rfl⟩


open Forms.Sve.St1bBi in
theorem gb10_st1bBi_repeat_distance {real : Type} [SailReal real]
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
    final₂.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    ∀ i, (enabled.drop bad.length).head? = some i →
      (enabled.drop retry.length).head? = some i →
      let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
      ∃ (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8)
          (last last₂ : Option Nat × Nat × Bool),
        Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
        Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ())) t ∧
        bad.getLast? = some last ∧ retry.getLast? = some last₂ ∧
        (va - addr last).toNat = (va - addr last₂).toNat := by
  intro retry bad failed positive enabled i first second addr
  have nd : enabled.Nodup := List.filter_sublist.nodup List.nodup_range'
  have count := sve_drop_lane_unique enabled nd _ _ i first second
  obtain ⟨eq,j,va,u,z,v,t,d,e,b₁,b₂,hj,_,_,_,call,call₂⟩ :=
    gb10_st1bBi_repeated_fault H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂
      aligned₂ view₂ hit₂ ok₂ user size start mask count failed positive
  have atLane : i = j := Option.some.inj (first.symm.trans hj)
  subst j
  have ne := List.ne_nil_of_length_pos positive
  obtain ⟨last,lastEq⟩ : ∃ last, bad.getLast? = some last := by
    cases e : bad.getLast? with
    | none => simp at e; exact (ne e).elim
    | some x => exact ⟨x,rfl⟩
  change bad = retry at eq
  exact ⟨va,u,z,v,t,d,e,b₁,b₂,last,last,call,call₂,lastEq,by rw [← eq]; exact lastEq,rfl⟩


end IsaWitness.Chip.GB10
end
