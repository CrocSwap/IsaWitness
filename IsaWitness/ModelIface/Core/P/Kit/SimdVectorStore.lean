/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore.Defs
import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.P.Kit.SimdReg
public import IsaWitness.ModelIface.Core.P.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.P.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep

@[expose] public noncomputable section

-- CORE: Length selection and SVE enablement consume only draw sites before the framed Z register
-- update.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg

theorem writeV_run {n : Nat} (i : Fin 32) (width : Width n) (value : Regs → BitVec n) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    V_set i.val n (value s.regs) s = (writeV i value).run s := by
  let s1 := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have hr : s1.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hv := currentLength_run s ready.el0 ready.noAArch32Above ready.aa64el0
      ready.implementationParameters
  have he : IsSVEEnabled s1.regs.PSTATE.EL s1 =
      .ok (activePlan s.regs).1 (BtiStep.bumpsState (activePlan s.regs).2 s1) := by
    have he0 : s1.regs.PSTATE.EL = EL0 := by rw [hr]; exact ready.el0
    have h32 : Regime.noAArch32Above s1.regs := by rw [hr]; exact ready.noAArch32Above
    have h64 : featureAt s1.regs .FEAT_AA64EL0 = true := by rw [hr]; exact ready.aa64el0
    rw [vectorEnabled_run s1 he0 h32 h64, hr]
  have hs : (BtiStep.bumpsState (activePlan s.regs).2 s1).regs = s.regs :=
    (BtiStep.bumpsState_regs _ _).trans hr
  have hx := store_run i width (value s.regs) (lengthAt s.regs) s s1
    (BtiStep.bumpsState (activePlan s.regs).2 s1) (activePlan s.regs).1 hv he
  rw [hx]
  cases hm : streaming s.regs <;>
    simp [writeV, testRegs, hm, lengthSetup_run, askEnabled_run, storeWith_run,
        BtiStep.bumpsState_regs, s1, hr, hs]

theorem agree_bInt {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_Int)
    (hm : Loc.bInt k ∈ ls) : r.bank_Int k = r'.bank_Int k := by
  have hp := congrArg (fun q : Regs => q.bank_Int k) (h _ hm)
  simpa [Loc.copy] using hp

theorem lengthAt_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
    (vlmem : ∀ l ∈ lengthReads, l ∈ ls) : ReadsRegs ls lengthAt := by
  have stream : ReadsRegs ls streaming := by simd_reads mem
  have host : ReadsRegs ls hostAt := by simd_reads mem
  have el2 : ReadsRegs ls el2At := by simd_reads mem
  have el3 : ReadsRegs ls hasEL3 := by simd_reads mem
  intro r r' h
  have feat := agree_features h (mem _ (by decide : Loc.field .FeatureImpl ∈ accessReads))
  have v1 := agree_b64 h .ZCR_EL1 (vlmem _ (by decide : Loc.bBitVec_64 .ZCR_EL1 ∈ lengthReads))
  have v2 := agree_b64 h .ZCR_EL2 (vlmem _ (by decide : Loc.bBitVec_64 .ZCR_EL2 ∈ lengthReads))
  have v3 := agree_b64 h .ZCR_EL3 (vlmem _ (by decide : Loc.bBitVec_64 .ZCR_EL3 ∈ lengthReads))
  have m1 := agree_b64 h .SMCR_EL1 (mem _ (by decide : Loc.bBitVec_64 .SMCR_EL1 ∈ accessReads))
  have m2 := agree_b64 h .SMCR_EL2 (mem _ (by decide : Loc.bBitVec_64 .SMCR_EL2 ∈ accessReads))
  have m3 := agree_b64 h .SMCR_EL3 (mem _ (by decide : Loc.bBitVec_64 .SMCR_EL3 ∈ accessReads))
  have mx1 := agree_bInt h .__max_implemented_sveveclen (vlmem _ (by
      decide : Loc.bInt .__max_implemented_sveveclen ∈ lengthReads))
  have mx2 := agree_bInt h .__max_implemented_smeveclen (vlmem _ (by
      decide : Loc.bInt .__max_implemented_smeveclen ∈ lengthReads))
  rw [lengthAt, lengthAt, stream r r' h]
  simp [lengthAtMode, maximumNonStreamingVectorLength, index, len1, len2, len3,
    host r r' h, el2 r r' h, el3 r r' h, featureAt_congr feat, v1, v2, v3, m1, m2, m3, mx1, mx2]

theorem lengthSetup_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls) (stream : Bool) {p :
    Prog}
    (hp : p.Reads ls) : (lengthSetup stream p).Reads ls := by
  unfold lengthSetup
  apply Prog.Reads.bump
  apply askHost_reads mem
  intro _
  apply askHost_reads mem
  intro host
  cases host
  · exact askEL2_reads mem (fun _ => hp)
  · exact hp

theorem storeWith_reads {ls : List Loc} {n : Nat} (i : Fin 32) (loc : Loc.z i ∈ ls)
    (value : Regs → BitVec n) (vlen : Regs → Int)
    (valueReads : ReadsRegs ls value) (lengthReads : ReadsRegs ls vlen) :
    (storeWith i (fun s => value s.regs) vlen).Reads ls := by
  unfold storeWith
  refine .choose (fun z => .setRegs ?_ .done)
  intro s s' r r' h₀ h₁ l hl
  simp only [List.mem_singleton] at hl
  subst l
  have hz : updatedZValue r._Z[i] (value s.regs) (vlen r) z =
      updatedZValue r'._Z[i] (value s'.regs) (vlen r') z := by
    rw [agree_Z h₁ i loc, valueReads _ _ h₀, lengthReads _ _ h₁]
  simp [updateZ, Loc.copy]
  exact congrArg (fun v => r'._Z.set i v) hz

theorem writeV_reads {ls : List Loc} {n : Nat} (i : Fin 32) (value : Regs → BitVec n)
    (mem : ∀ l ∈ accessReads, l ∈ ls) (vl : ∀ l ∈ lengthReads, l ∈ ls)
    (mode : ∀ l ∈ stateReads, l ∈ ls) (dst : Loc.z i ∈ ls) (hv : ReadsRegs ls value) :
    (writeV i value).Reads ls := by
  let finish := askEnabled fun enabled =>
    storeWith i (fun s => value s.regs) (fun r => if enabled then lengthAt r else 128)
  have hf : finish.Reads ls := by
    apply askEnabled_reads mem mode
    intro e
    apply storeWith_reads i dst value _ hv
    cases e
    · exact fun _ _ _ => rfl
    · exact lengthAt_reads mem vl
  unfold writeV
  exact testRegs_reads (by simd_reads mem) (lengthSetup_reads mem true hf) (lengthSetup_reads mem
      false hf)

theorem writeV_length_covers (r : Regs) (enabled : Bool) :
    128 ≤ (if enabled then SimdLength.lengthAt r else 128) := by
  cases enabled
  · exact Int.le_refl 128
  · have h : ValidImplementedVectorLength (SimdLength.lengthAt r) :=
      SimdLength.roundedLength_valid _ _
    simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> simp [h]


end IsaWitness.Std.SimdReg
