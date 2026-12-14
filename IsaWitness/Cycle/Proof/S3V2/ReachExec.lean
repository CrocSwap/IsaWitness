/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers

public section
noncomputable section

/-! [P] (D903/D998): Discharges our last 3 S3V2Top.Facts fields:
`reachExec_execInv`, `memPremises_reachExec`, and `s3_partReadyExec`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

private theorem agreeAt_of_restore_v2 {fp : Footprint} {before after : Regs}
    (hrest : Footprint.restore fp before after = before)
    {k : Loc} (hd : ∀ l ∈ fp, LocAlg.overlap k l = false) :
    LocAlg.AgreeAt k before after := by
  open Classical in
  let g : Regs → Regs := fun r => if r = before then after else r
  have fr : Footprint.Frames fp g := fun r => by
    dsimp only [g]; split
    · next h => subst h; exact hrest
    · exact hRA.restore_self fp r
  have h := hES.agree_of_disjoint fr (ls := [k])
    (fun k' hk' l hl => by rw [List.mem_singleton.mp hk']; exact hd l hl)
    before k (List.mem_singleton_self _)
  unfold LocAlg.AgreeAt
  simpa only [g, ↓reduceIte] using h

private theorem userMidFp_bInt_disj (k : Bank_Int) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.bInt k) l = false := by
  intro l hl
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem userMidFp_b64_disj (k : Bank_BitVec_64)
    (h1 : k ≠ .SPESampleEvents) (h2 : k ≠ .PMICNTR_EL0) (h3 : k ≠ .PMOVSSET_EL0)
    (h4 : k ≠ .PMOVSCLR_EL0) (h5 : k ≠ .PMCCNTR_EL0) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.bBitVec_64 k) l = false := by
  intro l hl
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact beq_false_of_ne (fun h => h1 (Loc.bBitVec_64.inj h))
    | exact beq_false_of_ne (fun h => h2 (Loc.bBitVec_64.inj h))
    | exact beq_false_of_ne (fun h => h3 (Loc.bBitVec_64.inj h))
    | exact beq_false_of_ne (fun h => h4 (Loc.bBitVec_64.inj h))
    | exact beq_false_of_ne (fun h => h5 (Loc.bBitVec_64.inj h))

private theorem userMidFp_b32_disj (k : Bank_BitVec_32) (h1 : k ≠ .__ThisInstr) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.bBitVec_32 k) l = false := by
  intro l hl
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact beq_false_of_ne (fun h => h1 (Loc.bBitVec_32.inj h))

private theorem userMidFp_bBool_disj (k : Bank_Bool)
    (h1 : k ≠ .__last_branch_valid) (h2 : k ≠ .SPESampleSubclassValid)
    (h3 : k ≠ .SPESamplePreviousBranchAddressValid) (h4 : k ≠ .__ExclusiveMonitorSet) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.bBool k) l = false := by
  intro l hl
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact beq_false_of_ne (fun h => h1 (Loc.bBool.inj h))
    | exact beq_false_of_ne (fun h => h2 (Loc.bBool.inj h))
    | exact beq_false_of_ne (fun h => h3 (Loc.bBool.inj h))
    | exact beq_false_of_ne (fun h => h4 (Loc.bBool.inj h))

private theorem userMidFp_transCtl_disj :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
  intro k hk
  unfold ArchFacts.translationControlLocs at hk
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · have h1 : ∀ x ∈ ([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
      .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
      .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
      .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
      .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
      .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
      .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
      .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
      .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
      .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
      .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
      .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
      .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
      .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
      .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
      .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).take 24,
      ∀ l ∈ userMidFp, LocAlg.overlap x l = false := by
      have hb : (([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
        .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
        .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
        .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
        .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
        .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
        .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
        .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
        .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
        .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
        .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
        .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
        .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
        .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
        .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
        .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).take 24).all
        (fun x => userMidFp.all (fun l => !LocAlg.overlap x l)) = true := by decide
      intro x hx l hl; simpa using List.all_eq_true.mp (List.all_eq_true.mp hb x hx) l hl
    have h2 : ∀ x ∈ ([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
      .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
      .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
      .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
      .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
      .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
      .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
      .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
      .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
      .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
      .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
      .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
      .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
      .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
      .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
      .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).drop 24,
      ∀ l ∈ userMidFp, LocAlg.overlap x l = false := by
      have hb : (([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
        .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
        .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
        .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
        .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
        .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
        .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
        .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
        .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
        .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
        .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
        .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
        .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
        .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
        .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
        .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).drop 24).all
        (fun x => userMidFp.all (fun l => !LocAlg.overlap x l)) = true := by decide
      intro x hx l hl; simpa using List.all_eq_true.mp (List.all_eq_true.mp hb x hx) l hl
    have hsp : ∀ (ls : List Loc), ∀ x ∈ ls, x ∈ ls.take 24 ∨ x ∈ ls.drop 24 := fun ls x hx => by
      rw [← List.take_append_drop 24 ls, List.mem_append] at hx; exact hx
    exact (hsp _ k hk).elim (h1 k) (h2 k)
  · have hok : ∀ x, (match x with
      | .bBool b => b != .__last_branch_valid && b != .SPESampleSubclassValid &&
          b != .SPESamplePreviousBranchAddressValid && b != .__ExclusiveMonitorSet
      | _ => false) = true → ∀ l ∈ userMidFp, LocAlg.overlap x l = false := by
      intro x hx
      cases x with
      | bBool b =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hx
        exact userMidFp_bBool_disj b hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
      | _ => cases hx
    have hbool : ∀ ls : List Loc, ls.all (fun x => match x with
      | .bBool b => b != .__last_branch_valid && b != .SPESampleSubclassValid &&
          b != .SPESamplePreviousBranchAddressValid && b != .__ExclusiveMonitorSet
      | _ => false) = true → ∀ x ∈ ls, ∀ l ∈ userMidFp, LocAlg.overlap x l = false :=
      fun ls h x hx => hok x (List.all_eq_true.mp h x hx)
    have hsplit : ∀ (ls : List Loc) (n : Nat),
        (∀ x ∈ ls.take n, ∀ l ∈ userMidFp, LocAlg.overlap x l = false) →
        (∀ x ∈ ls.drop n, ∀ l ∈ userMidFp, LocAlg.overlap x l = false) →
        ∀ x ∈ ls, ∀ l ∈ userMidFp, LocAlg.overlap x l = false := fun ls n hA hB x hx => by
      rw [← List.take_append_drop n ls, List.mem_append] at hx
      exact hx.elim (hA x) (hB x)
    exact hsplit ArchFacts.implementedLocs 100 (hbool _ (by decide))
      (hsplit _ 100 (hbool _ (by decide)) (hbool _ (by decide))) k hk

private theorem fetchRegs_transCtl_agree (s4 : State) :
    Agree ArchFacts.translationControlLocs s4.regs (fetchRegs s4 s4.regs._PC) := by
  let fp : Footprint := [.field .BTypeCompatible, .bBool .__InstructionStep, .bBool .InGuardedPage]
  let gp : Bool := fetchGuarded s4 s4.regs._PC
  let g : Regs → Regs := fun r =>
    Register.InGuardedPage.set gp
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))
  have fr : Footprint.Frames fp g := fun r => by
    simp only [fp, g, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
      Register.InGuardedPage, Register.__InstructionStep, Register.BTypeCompatible, Regs.ref_Bool]
    have h : (((r.bank_Bool.set .__InstructionStep false).set .InGuardedPage gp).set
        .__InstructionStep (r.bank_Bool .__InstructionStep)).set .InGuardedPage
        (r.bank_Bool .InGuardedPage) = r.bank_Bool := by
      funext k; simp only [RegMap.set]
      by_cases h1 : k = .InGuardedPage <;> by_cases h2 : k = .__InstructionStep <;> simp [h1, h2]
    rw [h]
  have hdisj : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ fp, LocAlg.overlap k l = false := by
    intro k hk
    unfold ArchFacts.translationControlLocs at hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · have hb : ([ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
        .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
        .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2,
        .bBitVec_128 .TTBR1_EL2, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
        .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .MAIR_EL1,
        .bBitVec_64 .MAIR_EL2, .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1,
        .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2, .bBitVec_64 .ID_AA64MMFR0_EL1,
        .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
        .bBitVec_64 .ID_AA64MMFR3_EL1, .field .FeatureImpl, .field .VariantImplemented,
        .bBool .__tlb_enabled, .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS,
        .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S, .bInt .__supported_pa_size,
        .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1, .bInt .__block_bbm_implemented,
        .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
        .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3,
        .bBitVec_64 .TTBR0_EL3, .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
        .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] : List Loc).all
        (fun x => fp.all (fun l => !LocAlg.overlap x l)) = true := by decide
      intro l hl; simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
    · have hbool : ∀ ls : List Loc, ls.all (fun x => match x with
        | .bBool b => b != .__InstructionStep && b != .InGuardedPage
        | _ => false) = true → ∀ x ∈ ls, ∀ l ∈ fp, LocAlg.overlap x l = false := by
        intro ls h x hx l hl
        have h' := List.all_eq_true.mp h x hx
        cases x with
        | bBool b =>
          simp only [Bool.and_eq_true, bne_iff_ne] at h'
          simp only [fp, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · rfl
          · exact beq_false_of_ne (fun e => h'.1 (Loc.bBool.inj e))
          · exact beq_false_of_ne (fun e => h'.2 (Loc.bBool.inj e))
        | _ => cases h'
      have hsplit : ∀ (ls : List Loc) (n : Nat),
          (∀ x ∈ ls.take n, ∀ l ∈ fp, LocAlg.overlap x l = false) →
          (∀ x ∈ ls.drop n, ∀ l ∈ fp, LocAlg.overlap x l = false) →
          ∀ x ∈ ls, ∀ l ∈ fp, LocAlg.overlap x l = false := fun ls n hA hB x hx => by
        rw [← List.take_append_drop n ls, List.mem_append] at hx
        exact hx.elim (hA x) (hB x)
      exact hsplit ArchFacts.implementedLocs 100 (hbool _ (by decide))
        (hsplit _ 100 (hbool _ (by decide)) (hbool _ (by decide))) k hk
  have hg : fetchRegs s4 s4.regs._PC = g s4.regs := by unfold fetchRegs; rfl
  rw [hg]
  exact hES.agree_of_disjoint fr hdisj s4.regs

private theorem bigEndian_run_noNV2_v2 (k : AccessType) (s : State)
    (hEl0 : s.regs.PSTATE.EL = EL0) (hNRW : s.regs.PSTATE.nRW = 0#1)
    (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true) (hNo32 : Regime.noAArch32Above s.regs)
    (hNoNV2 : featureAt s.regs .FEAT_NV2 = false) :
    Translate.runVal (BigEndian k) s = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
  have hpre : LdstKit.BigEnd.bigEndPre s.regs := ⟨hEl0, hNRW, hNo32, hAA64⟩
  by_cases hnv : (k == AccessType.AccessType_NV2) = false
  · unfold Translate.runVal
    rw [hBE.bigEndian_run' k hnv s hpre]
  · have hk : k = .AccessType_NV2 := by cases k <;> first | rfl | exact absurd rfl hnv
    subst hk
    have hEq : BigEndian .AccessType_NV2 s = BigEndian .AccessType_GPR s := by
      have hdraw_regs : ∀ (a : Bool) (t : State),
          ((match occLabel 739 s with
            | EStateM.Result.ok l s1 => undefined_bool_at l () s1
            | EStateM.Result.error e s1 => EStateM.Result.error e s1) = .ok a t) →
          t.regs = s.regs := fun a t h => by
        have h0 : (match occLabel 739 s with
            | EStateM.Result.ok l s1 => undefined_bool_at l () s1
            | EStateM.Result.error e s1 => EStateM.Result.error e s1) =
            .ok (oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState)
              (bumpState 739 s) := rfl
        rw [h0] at h; cases h; rfl
      unfold BigEndian
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      split
      · rename_i a s' hdraw
        have hs' : s'.regs = s.regs := hdraw_regs a s' hdraw
        have hfr : HaveNV2Ext () s' = .ok false s' := by
          unfold HaveNV2Ext
          have h1 := hMF.Model_EndOfDecode.feature_run .FEAT_NV2 s'
          rw [hs', hNoNV2] at h1
          exact h1
        simp only [hfr, Bool.false_and]
      · rfl
    unfold Translate.runVal
    rw [hEq, hBE.bigEndian_run' .AccessType_GPR rfl s hpre]

private theorem descStep_refl_v2 (c : Translate.Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩

private theorem takenInv_refl_v2 (s : State) : TakenInv s s :=
  ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ => descStep_refl_v2 _ _, fun _ h => h⟩

private theorem applyUpdate_isSome_v2 (ee : Bool) (mem : Std.ExtHashMap Nat (BitVec 8))
    (uo : Option Translate.LeafUpdate)
    (a : Nat) (h : (mem.get? a).isSome) : ((Translate.applyUpdate ee mem uo).get? a).isSome := by
  cases uo with
  | none => exact h
  | some u =>
    unfold Translate.applyUpdate
    have hstep : ∀ (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (v : BitVec 8),
        (m.get? a).isSome → ((m.insert k v).get? a).isSome := fun m k v hm => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _
      (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ h)))))))

private theorem applyUpdate_get?_outside_v2 (ee : Bool) (mem : Std.ExtHashMap Nat (BitVec 8))
    (u : Translate.LeafUpdate)
    (a : Nat) (hout : ¬ (u.addr ≤ a ∧ a < u.addr + 8)) :
    (Translate.applyUpdate ee mem (some u)).get? a = mem.get? a := by
  unfold Translate.applyUpdate
  have hstep : ∀ (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (v : BitVec 8), k ≠ a →
      (m.insert k v).get? a = m.get? a := fun m k v hne => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.getElem?_insert]
    simp [hne]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hstep _ _ _ (by omega), hstep _ _ _ (by omega), hstep _ _ _ (by omega),
      hstep _ _ _ (by omega), hstep _ _ _ (by omega), hstep _ _ _ (by omega),
      hstep _ _ _ (by omega), hstep _ _ _ (by omega)]

private theorem memOf_applyUpdate_v2 (ee : Bool) (mem : Std.ExtHashMap Nat (BitVec 8))
    (u : Translate.LeafUpdate) (a : Nat) :
    (Translate.applyUpdate ee mem (some u)).getD a 0 =
      Translate.writeDesc (fun x => mem.getD x 0) ee u.addr u.new a := by
  unfold Translate.writeDesc Translate.applyUpdate
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  have hins : ∀ (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (v : BitVec 8),
      (m.insert k v).getD a 0 = if k = a then v else m.getD a 0 := fun m k v => by
    rw [Std.ExtHashMap.getD_insert]
    by_cases h : k = a
    · simp [h]
    · simp [h, beq_false_of_ne]
  simp only [hins]
  by_cases h7 : u.addr + 7 = a
  · subst h7; simp [show u.addr ≤ u.addr + 7 ∧ u.addr + 7 < u.addr + 8 by omega]
  by_cases h6 : u.addr + 6 = a
  · subst h6; simp [show u.addr ≤ u.addr + 6 ∧ u.addr + 6 < u.addr + 8 by omega]
  by_cases h5 : u.addr + 5 = a
  · subst h5; simp [show u.addr ≤ u.addr + 5 ∧ u.addr + 5 < u.addr + 8 by omega]
  by_cases h4 : u.addr + 4 = a
  · subst h4; simp [show u.addr ≤ u.addr + 4 ∧ u.addr + 4 < u.addr + 8 by omega]
  by_cases h3 : u.addr + 3 = a
  · subst h3; simp [show u.addr ≤ u.addr + 3 ∧ u.addr + 3 < u.addr + 8 by omega]
  by_cases h2 : u.addr + 2 = a
  · subst h2; simp [show u.addr ≤ u.addr + 2 ∧ u.addr + 2 < u.addr + 8 by omega]
  by_cases h1 : u.addr + 1 = a
  · subst h1; simp [show u.addr ≤ u.addr + 1 ∧ u.addr + 1 < u.addr + 8 by omega]
  by_cases h0 : u.addr = a
  · subst h0; simp [show u.addr ≤ u.addr ∧ u.addr < u.addr + 8 by omega]
  have hout : ¬ (u.addr ≤ a ∧ a < u.addr + 8) := by omega
  simp [h7, h6, h5, h4, h3, h2, h1, h0, hout]

private def updVal_v2 (d : BitVec 64) (af db : Bool) : BitVec 64 :=
  let n1 := if af then d ||| (1#64 <<< 10) else d
  if db then n1 &&& ~~~(1#64 <<< 7) else n1

private theorem byte_testBit_v2 (x s j : Nat) :
    (((x >>> s) % 256) <<< s).testBit j =
      (decide (s ≤ j) && decide (j < s + 8) && x.testBit j) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ j
  · rw [show s + (j - s) = j by omega]
    by_cases h2 : j < s + 8
    · simp [h1, h2, show j - s < 8 by omega]
    · simp [h1, h2, show ¬ j - s < 8 by omega]
  · simp [show ¬ j ≥ s by omega, h1]

private theorem writeDesc_byte_v2 (m : Translate.PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64)
    (i : Nat) (hi : i < 8) :
    (Translate.writeDesc m ee A v (A + i)).toNat =
      (v.toNat >>> (8 * (if ee then 7 - i else i))) % 256 := by
  unfold Translate.writeDesc
  rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩, BitVec.toNat_ofNat, Nat.add_sub_cancel_left]

private theorem readDesc_writeDesc_v2 (m : Translate.PhysMem) (ee : Bool) (A : Nat)
    (v : BitVec 64) :
    Translate.readDesc (Translate.writeDesc m ee A v) ee A = v := by
  unfold Translate.readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [writeDesc_byte_v2 m ee A v 0 (by omega), writeDesc_byte_v2 m ee A v 1 (by omega),
    writeDesc_byte_v2 m ee A v 2 (by omega), writeDesc_byte_v2 m ee A v 3 (by omega),
    writeDesc_byte_v2 m ee A v 4 (by omega), writeDesc_byte_v2 m ee A v 5 (by omega),
    writeDesc_byte_v2 m ee A v 6 (by omega), writeDesc_byte_v2 m ee A v 7 (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro j
  have hlt : ¬ j < 64 → v.toNat.testBit j = false := fun h =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  cases ee <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_or,
      byte_testBit_v2, Nat.zero_testBit, Bool.false_or] <;>
    (cases hb : v.toNat.testBit j <;> by_cases hj : j < 64 <;> simp_all <;> omega)

private theorem readDesc_writeDesc_other_v2 (m : Translate.PhysMem) (ee : Bool) (A : Nat)
    (v : BitVec 64) (x : Nat) (hA : A % 8 = 0) (hx : x % 8 = 0) (hne : x ≠ A) :
    Translate.readDesc (Translate.writeDesc m ee A v) ee x = Translate.readDesc m ee x := by
  unfold Translate.readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  have hb : ∀ i < 8, Translate.writeDesc m ee A v (x + i) = m (x + i) := fun i hi => by
    unfold Translate.writeDesc; rw [if_neg (by omega)]
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem descStep_updVal_v2 {c : Translate.Cfg} {d : BitVec 64} {af db : Bool}
    (haf : af = true → c.ha = true)
    (hdb : db = true → c.dbmWritable d.toNat = true) :
    DescStep c d (updVal_v2 d af db) := by
  have hd_hi : ∀ k, ¬ k < 64 → d.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d.isLt
      (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ k)))
  have hmask : ∀ k, (~~~(1#64 <<< 7)).toNat.testBit k = (decide (k < 64) && decide (k ≠ 7)) := by
    intro k
    change (~~~(1#64 <<< 7)).getLsbD k = (decide (k < 64) && decide (k ≠ 7))
    rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    by_cases hk : k < 64
    · by_cases h7 : k = 7 <;> simp [hk, h7] <;> omega
    · simp [hk]
  have h10 : ∀ k, (1#64 <<< 10).toNat.testBit k = decide (k = 10) := fun k => by
    rw [show (1#64 <<< 10).toNat = 2 ^ 10 from rfl, Nat.testBit_two_pow]
    by_cases h : k = 10 <;> simp [h, eq_comm]
  have hbit : ∀ k, (updVal_v2 d af db).toNat.testBit k =
      if k < 64 then
        ((if k = 10 ∧ af then true else d.toNat.testBit k) && !(k = 7 ∧ db))
      else false := fun k => by
    unfold updVal_v2
    cases af <;> cases db <;>
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and, BitVec.toNat_or,
        Nat.testBit_and, Nat.testBit_or]
    · by_cases hk : k < 64
      · simp [hk]
      · simp [hk, hd_hi k hk]
    · rw [hmask k]
      by_cases hk : k < 64 <;> by_cases h7 : k = 7 <;> simp [hk, h7]
    · rw [h10 k]
      by_cases hk : k < 64
      · by_cases h10' : k = 10 <;> simp [hk, h10']
      · simp [hk, show k ≠ 10 by omega, hd_hi k hk]
    · rw [h10 k, hmask k]
      by_cases hk : k < 64 <;> by_cases h7 : k = 7 <;> by_cases h10' : k = 10 <;>
        simp [hk, h7, h10']
  refine ⟨fun k hk7 hk10 => ?_, fun h10' => ?_, fun hha => ?_, ?_⟩
  · rw [hbit k]
    by_cases hk : k < 64
    · simp [hk, hk7, hk10]
    · simp [hk, hd_hi k hk]
  · rw [hbit 10]; simp [h10']
  · rw [hbit 10]
    have haf' : af = false := by
      cases af with
      | false => rfl
      | true => rw [haf rfl] at hha; cases hha
    simp [haf']
  · cases db with
    | false => exact .inr (by rw [hbit 7]; simp)
    | true => exact .inl (hdb rfl)

private theorem takenInv_update_v2
    (hWUF : ArchFacts.WalkUpdateIsFlags)
    (hSWC : ArchFacts.CfgAtSharedWalkControls)
    (hRA8 : ∀ c mem acc va, ∀ d ∈ (Translate.translate c mem acc va).reads, d % 8 = 0)
    {s e' : State} {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt s va = some c)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {u : Translate.LeafUpdate} (hu : alt.update = some u)
    (htags : e'.tags = s.tags) (hmem : e'.mem = Translate.applyUpdate c.ee s.mem (some u)) :
    TakenInv s e' := by
  obtain ⟨hA8, hAr, hold, af, db, haf, hdb, hlu⟩ :=
    hWUF c (Translate.memOf s) acc va alt u halt hu
  have hnew : u.new = updVal_v2 u.old af db := by
    cases af <;> cases db <;>
      simp only [Translate.leafUpdate, updVal_v2, Bool.false_eq_true, ↓reduceIte] at hlu ⊢ <;>
      (split at hlu <;> first | exact (Option.some.inj hlu) ▸ rfl | cases hlu)
  have hm' : Translate.memOf e' = Translate.writeDesc (Translate.memOf s) c.ee u.addr u.new := by
    funext a
    unfold Translate.memOf
    rw [hmem]
    exact memOf_applyUpdate_v2 c.ee s.mem u a
  refine ⟨htags, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_,
    fun a ha => by rw [hmem]; exact applyUpdate_isSome_v2 c.ee s.mem (some u) a ha⟩
  · refine .inr ⟨va, c, acc, hcfg, u.addr, hAr, ?_⟩
    apply Classical.byContradiction
    intro hout
    apply ha
    rw [hmem]
    exact applyUpdate_get?_outside_v2 c.ee s.mem u a hout
  · obtain ⟨-, hee, hha, hhd⟩ := hSWC s va va' c c' hcfg hc'
    have hd8 := hRA8 c' (Translate.memOf s) acc' va' d hd
    rw [hm', hee]
    by_cases hda : d = u.addr
    · subst hda
      rw [readDesc_writeDesc_v2, hnew]
      rw [show Translate.readDesc (Translate.memOf s) c'.ee u.addr = u.old by rw [hold, hee]]
      refine descStep_updVal_v2 (fun h => hha ▸ haf h) (fun h => ?_)
      have := (hdb h).2
      unfold Translate.Cfg.dbmWritable at this ⊢
      rw [← hha, ← hhd]; exact this
    · rw [readDesc_writeDesc_other_v2 _ _ _ _ _ hA8 hd8 hda]
      exact descStep_refl_v2 _ _

private theorem b64_eq_of_restore {before after : Regs}
    (hrest : Footprint.restore userMidFp before after = before) (k : Bank_BitVec_64)
    (h1 : k ≠ .SPESampleEvents) (h2 : k ≠ .PMICNTR_EL0) (h3 : k ≠ .PMOVSSET_EL0)
    (h4 : k ≠ .PMOVSCLR_EL0) (h5 : k ≠ .PMCCNTR_EL0) :
    after.bank_BitVec_64 k = before.bank_BitVec_64 k := by
  have ha := agreeAt_of_restore_v2 hrest (userMidFp_b64_disj k h1 h2 h3 h4 h5)
  have := congrArg (fun q : Regs => q.bank_BitVec_64 k) ha
  simpa [Loc.copy, RegMap.set] using this.symm

private theorem b32_eq_of_restore {before after : Regs}
    (hrest : Footprint.restore userMidFp before after = before) (k : Bank_BitVec_32)
    (h1 : k ≠ .__ThisInstr) :
    after.bank_BitVec_32 k = before.bank_BitVec_32 k := by
  have ha := agreeAt_of_restore_v2 hrest (userMidFp_b32_disj k h1)
  have := congrArg (fun q : Regs => q.bank_BitVec_32 k) ha
  simpa [Loc.copy, RegMap.set] using this.symm

private theorem bInt_eq_of_restore {before after : Regs}
    (hrest : Footprint.restore userMidFp before after = before) (k : Bank_Int) :
    after.bank_Int k = before.bank_Int k := by
  have ha := agreeAt_of_restore_v2 hrest (userMidFp_bInt_disj k)
  have := congrArg (fun q : Regs => q.bank_Int k) ha
  simpa [Loc.copy, RegMap.set] using this.symm

private theorem feat_eq_of_restore {before after : Regs}
    (hrest : Footprint.restore userMidFp before after = before) :
    after.FeatureImpl = before.FeatureImpl := by
  have hdisj : ∀ l ∈ userMidFp, LocAlg.overlap (.field .FeatureImpl) l = false := by
    have hb : userMidFp.all (fun l => !LocAlg.overlap (.field .FeatureImpl) l) = true := by decide
    intro l hl; simpa using List.all_eq_true.mp hb l hl
  have ha := agreeAt_of_restore_v2 hrest hdisj
  have := congrArg (fun q : Regs => q.FeatureImpl) ha
  simpa [Loc.copy] using this.symm

private theorem kmc_of_userMid {r1 r2 : Regs}
    (hrest : Footprint.restore userMidFp r1 r2 = r1) (hK : KernelMaintainedCfg r1) :
    KernelMaintainedCfg r2 := by
  have e32 : ∀ k, k ≠ .__ThisInstr → r2.bank_BitVec_32 k = r1.bank_BitVec_32 k :=
    fun k hk => b32_eq_of_restore hrest k hk
  have e64 : ∀ k, k ≠ .SPESampleEvents → k ≠ .PMICNTR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMOVSCLR_EL0 → k ≠ .PMCCNTR_EL0 → r2.bank_BitVec_64 k = r1.bank_BitVec_64 k :=
    fun k h1 h2 h3 h4 h5 => b64_eq_of_restore hrest k h1 h2 h3 h4 h5
  have eb : r2.bank_Bool .SPESampleInFlight = r1.bank_Bool .SPESampleInFlight := by
    have ha := agreeAt_of_restore_v2 hrest
      (userMidFp_bBool_disj .SPESampleInFlight (by decide) (by decide) (by decide) (by decide))
    have := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight) ha
    simpa [Loc.copy, RegMap.set] using this.symm
  have hf := feat_eq_of_restore hrest
  have a1 := e32 ._EDSCR (by decide)
  have a2 := e32 .EDESR (by decide)
  have a3 := e32 ._EDECCR (by decide)
  have a4 := e32 .EDECR (by decide)
  have b1 := e64 .OSECCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 := e64 .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b3 := e64 .PMBLIMITR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b4 := e64 .PMSCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b5 := e64 .PMSCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b6 := e64 .BRBCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b7 := e64 .BRBCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨atoms, edscr, mair, e0pd1⟩ := hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have h0 := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      simpa only [Atom.holds, a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, eb] using h0
  · simpa only [Atom.holds, a1] using edscr
  · have m1 : Register.MAIR_EL1.get r2 = Register.MAIR_EL1.get r1 :=
      e64 .MAIR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have m2 : Register.MAIR_EL2.get r2 = Register.MAIR_EL2.get r1 :=
      e64 .MAIR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have m3 : Register.MAIR_EL3.get r2 = Register.MAIR_EL3.get r1 :=
      e64 .MAIR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfa : ∀ f, featureAt r2 f = featureAt r1 f := fun f => by simp only [featureAt, hf]
    unfold MairEncodingsWellFormed MairByteOk at mair ⊢
    simpa only [m1, m2, m3, hfa] using mair
  · unfold EL0E0pd1 at e0pd1 ⊢
    have s3 := e64 .SCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := e64 .HCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have t1 := e64 .TCR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have t2 := e64 .TCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have sc := e32 .SCR (by decide)
    simpa only [featureAt, hf, s3, h2, t1, t2, sc] using e0pd1

private theorem fetchRegs_feat (s4 : State) :
    (fetchRegs s4 s4.regs._PC).FeatureImpl = s4.regs.FeatureImpl := rfl

private theorem fetchRegs_bInt (s4 : State) (k : Bank_Int) :
    (fetchRegs s4 s4.regs._PC).bank_Int k = s4.regs.bank_Int k := rfl

private theorem fetchRegs_b64 (s4 : State) (k : Bank_BitVec_64) :
    (fetchRegs s4 s4.regs._PC).bank_BitVec_64 k = s4.regs.bank_BitVec_64 k := rfl

private theorem fetchRegs_b32 (s4 : State) (k : Bank_BitVec_32) :
    (fetchRegs s4 s4.regs._PC).bank_BitVec_32 k = s4.regs.bank_BitVec_32 k := rfl

private theorem fetchRegs_shouldAdvanceIT (s4 : State) :
    Register.ShouldAdvanceIT.get (fetchRegs s4 s4.regs._PC) =
      Register.ShouldAdvanceIT.get s4.regs := rfl

private theorem kmc_of_fetchRegs (s4 : State) (hK : KernelMaintainedCfg s4.regs) :
    KernelMaintainedCfg (fetchRegs s4 s4.regs._PC) := by
  have hSpe : (fetchRegs s4 s4.regs._PC).bank_Bool .SPESampleInFlight =
      s4.regs.bank_Bool .SPESampleInFlight := by
    unfold fetchRegs; simp [Register.InGuardedPage, Register.__InstructionStep,
      Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
  obtain ⟨atoms, edscr, mair, e0pd1⟩ := hK
  refine ⟨fun a ha => ?_, edscr, mair, e0pd1⟩
  have h0 := atoms a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simpa only [Atom.holds, fetchRegs_b32, fetchRegs_b64, fetchRegs_feat, hSpe] using h0

/-- **Discharges `S3V2Top.Facts.reachExec_execInv`** (D903/D998). -/
theorem reachExec_execInv (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hWUF : ArchFacts.WalkUpdateIsFlags)
    (hSWC : ArchFacts.CfgAtSharedWalkControls)
    (hRA8 : ∀ c mem acc va, ∀ d ∈ (Translate.translate c mem acc va).reads, d % 8 = 0)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.reachExec_execInv canon := by
  intro inv s c acc H sF sX drawn w hReach
  obtain ⟨s4, hRF, hF, hMid⟩ := hReach
  obtain ⟨hRegsF, hCF, htagsF, hregs4, hmem4, htags4, hCfg4,
    alt, haltMem, pa, a, nG, gp, haltOk, hmemF, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  obtain ⟨hC4, hU4, _⟩ := s4_chain_v2 hCL H hRF
  obtain ⟨sX', hmid', hCX', hmemX', htagsX', hEncX', hItX', hrestX'⟩ :=
    hEC.userMid_step sF .__A64 w hCF
  have hsXEq : sX' = sX := (EStateM.Result.ok.inj (hmid'.symm.trans hMid)).2
  subst sX'
  have hItF : Register.ShouldAdvanceIT.get sF.regs = false := by
    rw [hRegsF, fetchRegs_shouldAdvanceIT, hregs4]; rfl
  have hItX : Register.ShouldAdvanceIT.get sX.regs = false := hItX'.trans hItF
  have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := feat_eq_of_restore hrestX'
    rw [hRegsF, fetchRegs_feat, hregs4] at h1; exact h1
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by
    simp only [featureAt, hFIX]
  have hSveX : Register.__max_implemented_sveveclen.get sX.regs =
      Register.__max_implemented_sveveclen.get s.regs := by
    have h1 := bInt_eq_of_restore hrestX' .__max_implemented_sveveclen
    rw [hRegsF, fetchRegs_bInt, hregs4] at h1; exact h1
  have hSmeX : Register.__max_implemented_smeveclen.get sX.regs =
      Register.__max_implemented_smeveclen.get s.regs := by
    have h1 := bInt_eq_of_restore hrestX' .__max_implemented_smeveclen
    rw [hRegsF, fetchRegs_bInt, hregs4] at h1; exact h1
  have hSyncX : CycleSynchronousEntryConfig sX.regs := by
    have hs := H.syncCfg
    unfold CycleSynchronousEntryConfig IsaWitness.Std.Exception.EntryLivenessConfig
      IsaWitness.Std.Regime.noAArch32Above ImplementationParametersWellFormed
      maximumNonStreamingVectorLength at hs ⊢
    simpa only [hfeat, hSveX, hSmeX] using hs
  have hKmcF : KernelMaintainedCfg sF.regs := by
    rw [hRegsF]; exact kmc_of_fetchRegs s4 hU4.cfg.software
  have hKmcX : KernelMaintainedCfg sX.regs := kmc_of_userMid hrestX' hKmcF
  have hExecX : ExecInv sX sX :=
    ⟨⟨hCX', ⟨hSyncX, hEncX'⟩, hKmcX, hItX, fun _ => rfl, takenInv_refl_v2 sX⟩,
     fun k _ => LocAlg.copy_self k sX.regs⟩
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va => by
    have h1 : Translate.cfgAt sX va = Translate.cfgAt sF va :=
      hCL sF sX va (fun k hk => agreeAt_of_restore_v2 hrestX' (userMidFp_transCtl_disj k hk))
    have h2 : Translate.cfgAt sF va = Translate.cfgAt s4 va :=
      hCL s4 sF va (by rw [hRegsF]; exact fetchRegs_transCtl_agree s4)
    exact h1.trans (h2.trans (hCfg4 va))
  have hMemX_eq : sX.mem = Translate.applyUpdate c.ee s.mem alt.update := hmemX'.trans hmemF
  have hIn0 : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  let sM : State := { s with mem := sX.mem }
  have hTI : TakenInv s sM := by
    cases hu : alt.update with
    | none =>
      have hm : sM.mem = s.mem := by rw [hu] at hMemX_eq; exact hMemX_eq
      exact IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm rfl (takenInv_refl_v2 s)
    | some u =>
      exact takenInv_update_v2 hWUF hSWC hRA8 hIn0.cfg haltMem hu rfl
        (by rw [hu] at hMemX_eq; exact hMemX_eq)
  have hMemOfEq : Translate.memOf sX = Translate.memOf sM := rfl
  have hBackedRam : ∀ a, BackedRam s a → BackedRam sX a := fun a ha =>
    ⟨by rw [hMemX_eq]; exact applyUpdate_isSome_v2 c.ee s.mem alt.update a ha.1, ha.2⟩
  have hLittleX : ∀ k : AccessType, Translate.runVal (BigEndian k) sX = some false := fun k => by
    have hRunS := bigEndian_run_noNV2_v2 k s H.ready.el0 H.ready.aarch64 H.ready.aa64el0
      H.ready.noAArch32Above H.syncCfg.2.2
    have hRunX := bigEndian_run_noNV2_v2 k sX hCX'.1.user.el0 hCX'.1.user.aarch64
      hCX'.1.user.aa64el0 hCX'.1.user.noAArch32Above hSyncX.2.2
    have hEndS : LdstKit.BigEnd.bigEnd0 s.regs = false :=
      Option.some.inj (hRunS.symm.trans (H.hdataBacked.littleEndian k))
    have hb64 : ∀ bk, bk ≠ .SPESampleEvents → bk ≠ .PMICNTR_EL0 → bk ≠ .PMOVSSET_EL0 →
        bk ≠ .PMOVSCLR_EL0 → bk ≠ .PMCCNTR_EL0 →
        sX.regs.bank_BitVec_64 bk = s.regs.bank_BitVec_64 bk := fun bk h1 h2 h3 h4 h5 => by
      have hm := b64_eq_of_restore hrestX' bk h1 h2 h3 h4 h5
      rw [hRegsF, fetchRegs_b64, hregs4] at hm; exact hm
    have hEndEq : LdstKit.BigEnd.bigEnd0 sX.regs = LdstKit.BigEnd.bigEnd0 s.regs := by
      unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.el2At
        SimdAccess.hostBits SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
        SimdAccess.secureEL2 SimdAccess.secureEL2Allowed
      have h1 := hb64 .HCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h2 := hb64 .SCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3 := hb64 .SCTLR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h4 := hb64 .SCTLR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [Register.HCR_EL2, Register.SCR_EL3, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Regs.ref_BitVec_64, featureAt, hFIX, h1, h2, h3, h4]
      rfl
    rw [hRunX, hEndEq, hEndS]
  refine ⟨hExecX, ?_, hCX'.1.user.aarch64, hFIX⟩
  exact {
    cfg := fun va => by rw [hCfgX]; exact H.hdataBacked.cfg va
    walkBacked := fun va c' hc' a' ha' d hd i hi => by
      rw [hCfgX] at hc'; rw [hMemOfEq] at hd
      have ⟨hReads, _⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hTI hc' a'
      rw [hReads] at hd
      exact hBackedRam _ (H.hdataBacked.walkBacked va c' hc' a' ha' d hd i hi)
    pageBacked := fun va c' hc' a' ha' alt' halt' pa' attrs' nG' gp' hok' => by
      rw [hCfgX] at hc'; rw [hMemOfEq] at halt'
      have ⟨_, hAlts⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hTI hc' a'
      obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
      obtain ⟨hBound, hPage⟩ :=
        H.hdataBacked.pageBacked va c' hc' a' ha' alt0 halt0 pa' attrs' nG' gp' hok0
      exact ⟨hBound, fun i hi => hBackedRam _ (hPage i hi)⟩
    tablesProtected := fun va c' hc' a' ha' hw' alt' halt' pa' attrs' nG' gp' hok'
        va2 c2 hc2 a2 d hd => by
      rw [hCfgX] at hc' hc2; rw [hMemOfEq] at halt' hd
      have ⟨_, hAlts⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hTI hc' a'
      obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
      have ⟨hReads2, _⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hTI hc2 a2
      rw [hReads2] at hd
      exact H.hdataBacked.tablesProtected va c' hc' a' ha' hw' alt0 halt0 pa' attrs' nG' gp'
        hok0 va2 c2 hc2 a2 d hd
    littleEndian := hLittleX }

/-- **Discharges `S3V2Top.Facts.memPremises_reachExec`** (D903/D998). -/
theorem memPremises_reachExec (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.memPremises_reachExec canon := by
  intro inv s c acc H sF sX drawn w hReach hM
  obtain ⟨s4, hRF, hF, hMid⟩ := hReach
  obtain ⟨hRegsF, hCF, _, hregs4, _, _, hCfg4, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  obtain ⟨sX', hmid', hCX', _, _, _, _, hrestX'⟩ := hEC.userMid_step sF .__A64 w hCF
  have hsXEq : sX' = sX := (EStateM.Result.ok.inj (hmid'.symm.trans hMid)).2
  subst sX'
  have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := feat_eq_of_restore hrestX'
    rw [hRegsF, fetchRegs_feat, hregs4] at h1; exact h1
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by
    simp only [featureAt, hFIX]
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va => by
    have h1 : Translate.cfgAt sX va = Translate.cfgAt sF va :=
      hCL sF sX va (fun k hk => agreeAt_of_restore_v2 hrestX' (userMidFp_transCtl_disj k hk))
    have h2 : Translate.cfgAt sF va = Translate.cfgAt s4 va :=
      hCL s4 sF va (by rw [hRegsF]; exact fetchRegs_transCtl_agree s4)
    exact h1.trans (h2.trans (hCfg4 va))
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (H.hdataBacked.cfg 0#64)
  have hcX : Translate.cfgAt sX 0#64 = some c0 := (hCfgX 0#64).trans hc0
  obtain ⟨_, hF0⟩ := hTF.cfgAt_facts hc0
  obtain ⟨_, hFX⟩ := hTF.cfgAt_facts hcX
  have hS1 : sX.regs.bank_BitVec_64 .SCTLR_EL1 = s.regs.bank_BitVec_64 .SCTLR_EL1 := by
    have h1 := b64_eq_of_restore hrestX' .SCTLR_EL1
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hRegsF, fetchRegs_b64, hregs4] at h1; exact h1
  have hS2 : sX.regs.bank_BitVec_64 .SCTLR_EL2 = s.regs.bank_BitVec_64 .SCTLR_EL2 := by
    have h1 := b64_eq_of_restore hrestX' .SCTLR_EL2
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hRegsF, fetchRegs_b64, hregs4] at h1; exact h1
  have hAlEq : Translate.runVal (AlignmentEnforced ()) sX =
      Translate.runVal (AlignmentEnforced ()) s := by
    rw [hMH.alignmentEnforced_of_regime hCX'.1.user.el0 hCX'.1.user.noAArch32Above
          hFX.v1 hFX.regime,
        hMH.alignmentEnforced_of_regime H.ready.el0 H.ready.noAArch32Above hF0.v1 hF0.regime]
    simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, hS1, hS2]
  exact {
    lse2 := (hfeat .FEAT_LSE2).trans hM.lse2
    noMTE2 := (hfeat .FEAT_MTE2).trans hM.noMTE2
    noAlignCheck := hAlEq.trans hM.noAlignCheck }

private theorem halted_of_off_v2 {s : State} (hoff : Debug.Off s) :
    Halted () s = .ok false s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  obtain ⟨u, hu, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  rw [hRun.edscr_read_run] at hu
  have hweq : w = IsaWitness.Std.Exception.edscrB s.regs := (EStateM.Result.ok.inj hu).1.symm
  rw [hRun.halted_run]
  unfold IsaWitness.Std.Exception.haltedB
  rw [← hweq]
  rcases hst with h | h <;> simp [h]

private def cover_v2 (pre : List Form) (m v : BitVec 32) : Nat → Bool
  | 0 => false
  | n + 1 => pre.any (fun g => (g.mask &&& ~~~m) == 0 && (v &&& g.mask) == g.value &&
      g.reserved.all (fun c => ((v ^^^ c.2) &&& m &&& c.1) != 0 ||
        cover_v2 pre (m ||| c.1) (v ||| c.2) n))

private def chk_v2 (pre : List Form) : List Form → Bool
  | [] => true
  | f :: rest => (f.seeFloor.isNone || cover_v2 pre f.mask f.value 3) && chk_v2 (pre ++ [f]) rest

private theorem bit_cover_v2 {w m gm : BitVec 32} (h1 : gm &&& ~~~m = 0) :
    w &&& m &&& gm = w &&& gm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (BitVec.getLsbD · i) h1
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at e ⊢
  revert e; cases w.getLsbD i <;> cases m.getLsbD i <;> cases gm.getLsbD i <;> simp

private theorem bit_inter_v2 (w m c1 : BitVec 32) :
    w &&& (m ||| c1) = (w &&& m) ||| (w &&& c1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases w.getLsbD i <;> cases m.getLsbD i <;> cases c1.getLsbD i <;> simp

private theorem bit_miss_v2 (w m c1 : BitVec 32) :
    ((w &&& m) ^^^ (w &&& c1)) &&& m &&& c1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases w.getLsbD i <;> cases m.getLsbD i <;> cases c1.getLsbD i <;> simp

private theorem cover_sound_v2 (pre : List Form) : ∀ (n : Nat) (m v w : BitVec 32),
    cover_v2 pre m v n = true → w &&& m = v → ∃ g ∈ pre, matchesForm g w = true := by
  intro n
  induction n with
  | zero => intro m v w h; simp [cover_v2] at h
  | succ n ih =>
    intro m v w h hw
    simp only [cover_v2, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨g, hg, ⟨hgm, hgv⟩, hres⟩ := h
    have hmask : w &&& g.mask = g.value := by rw [← hgv, ← hw, bit_cover_v2 hgm]
    by_cases hmg : matchesForm g w = true
    · exact ⟨g, hg, hmg⟩
    · have hex : ∃ c ∈ g.reserved, w &&& c.1 = c.2 := by
        apply Classical.byContradiction
        intro hne
        apply hmg
        unfold matchesForm
        simp only [hmask, beq_self_eq_true, Bool.true_and, List.all_eq_true, bne_iff_ne, ne_eq]
        intro c hc e
        exact hne ⟨c, hc, e⟩
      obtain ⟨c, hc, hwc⟩ := hex
      rcases hres c hc with hmiss | hrec
      · exact absurd (by rw [← hw, ← hwc]; exact bit_miss_v2 w m c.1) hmiss
      · exact ih _ _ w hrec (by rw [bit_inter_v2, hw, hwc])

private theorem chk_sound_v2 : ∀ (l pre : List Form), chk_v2 pre l = true →
    ∀ (xs : List Form) (a : Form) (bs : List Form), l = xs ++ a :: bs →
      a.seeFloor.isSome = true → cover_v2 (pre ++ xs) a.mask a.value 3 = true := by
  intro l
  induction l with
  | nil => intro pre _ xs a bs h; simp at h
  | cons f rest ih =>
    intro pre h xs a bs hl hs
    simp only [chk_v2, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hf, hrest⟩ := h
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      rcases hf with hn | hc
      · simp [Option.isNone_iff_eq_none] at hn; simp [hn] at hs
      · simpa using hc
    | cons x xs' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨hx, hl'⟩ := hl
      have := ih (pre ++ [f]) hrest xs' a bs hl' hs
      simpa [List.append_assoc, hx] using this

private theorem chk_allForms_v2 : chk_v2 [] allForms = true := by decide +kernel

private theorem classifyForm_seeFloor_v2 {w : BitVec 32} {f : Form} (h : classifyForm w = some f) :
    f.seeFloor = none := by
  unfold classifyForm at h
  obtain ⟨hp, xs, bs, hl, hpre⟩ := List.find?_eq_some_iff_append.1 h
  cases hfl : f.seeFloor with
  | none => rfl
  | some k =>
    exfalso
    have hc := chk_sound_v2 allForms [] chk_allForms_v2 xs f bs hl (by simp [hfl])
    have hmask : w &&& f.mask = f.value := by
      unfold matchesForm at hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    obtain ⟨g, hg, hm⟩ := cover_sound_v2 xs 3 _ _ w (by simpa using hc) hmask
    have := hpre g hg
    simp [hm] at this

private theorem allForms_seeIndex_v2 :
    allForms.all (fun f => decide (-1 < f.seeIndex)) = true := by decide +kernel

private theorem classifyForm_seeIndex_v2 {w : BitVec 32} {f : Form} (h : classifyForm w = some f) :
    -1 < f.seeIndex := by
  unfold classifyForm at h
  have hm := List.mem_of_find?_eq_some h
  have := List.all_eq_true.1 allForms_seeIndex_v2 f hm
  simpa using this

/-- **Discharges `S3V2Top.Facts.s3_partReadyExec`** (D903/D998). -/
theorem s3_partReadyExec (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.s3_partReadyExec canon := by
  intro inv s c acc H sF sX drawn w d hReach hcl
  have hMX := memPremises_reachExec canon hCL hSA hS4 H hReach H.memCfg
  obtain ⟨s4, hRF, hF, hMid⟩ := hReach
  obtain ⟨hRegsF, hCF, _, hregs4, _, _, _, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  obtain ⟨_, hU4, _⟩ := s4_chain_v2 hCL H hRF
  obtain ⟨sX', hmid', hCX', _, _, _, _, hrestX'⟩ := hEC.userMid_step sF .__A64 w hCF
  have hsXEq : sX' = sX := (EStateM.Result.ok.inj (hmid'.symm.trans hMid)).2
  subst sX'
  have hFIX : sX.regs.FeatureImpl = s4.regs.FeatureImpl := by
    have h1 := feat_eq_of_restore hrestX'
    rw [hRegsF, fetchRegs_feat] at h1; exact h1
  have hIntX : ∀ k, sX.regs.bank_Int k = s4.regs.bank_Int k := fun k => by
    have h1 := bInt_eq_of_restore hrestX' k
    rw [hRegsF, fetchRegs_bInt] at h1; exact h1
  have hb64 : ∀ k, k ≠ .SPESampleEvents → k ≠ .PMICNTR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMOVSCLR_EL0 → k ≠ .PMCCNTR_EL0 →
      sX.regs.bank_BitVec_64 k = s4.regs.bank_BitVec_64 k := fun k h1 h2 h3 h4 h5 => by
    have hm := b64_eq_of_restore hrestX' k h1 h2 h3 h4 h5
    rw [hRegsF, fetchRegs_b64] at hm; exact hm
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s4.regs f := fun f => by
    simp only [featureAt, hFIX]
  have hsee : Register.SEE.get sX.regs < 0 := by
    change sX.regs.bank_Int .SEE < 0; rw [hIntX]; exact hU4.seeClean
  have hcf : classifyForm w = some d.form := by
    unfold classify at hcl
    split at hcl
    · cases hcl
    · rename_i f hf
      split at hcl
      · cases hcl
      · split at hcl
        · cases hcl; exact hf
        · cases hcl
  have hidx := classifyForm_seeIndex_v2 hcf
  have hfl := classifyForm_seeFloor_v2 hcf
  have hImplX : ImplementationParametersWellFormed sX.regs := by
    have hi := hU4.implementationParameters
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength at hi ⊢
    have h1 : Register.__max_implemented_sveveclen.get sX.regs =
        Register.__max_implemented_sveveclen.get s4.regs := hIntX .__max_implemented_sveveclen
    have h2 : Register.__max_implemented_smeveclen.get sX.regs =
        Register.__max_implemented_smeveclen.get s4.regs := hIntX .__max_implemented_smeveclen
    simpa only [hfeat, h1, h2] using hi
  have hCensusX : CensusReady sX.regs := by
    have hc := hU4.census
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · have ⟨hd1, hd2, hd3⟩ := hc.debugResources
      have h1 := hIntX .NUM_BREAKPOINTS
      have h2 := hIntX .__num_ctx_breakpoints
      have h3 := hIntX .NUM_WATCHPOINTS
      have hlim : debugCountLimit sX.regs = debugCountLimit s4.regs := by
        unfold debugCountLimit; simp only [hfeat]
      refine ⟨?_, ?_, ?_⟩
      · change DebugCountOk (debugCountLimit sX.regs) (sX.regs.bank_Int .NUM_BREAKPOINTS)
        rw [hlim, h1]; exact hd1
      · change DebugCountOk (debugCountLimit sX.regs) (sX.regs.bank_Int .NUM_WATCHPOINTS)
        rw [hlim, h3]; exact hd2
      · change sX.regs.bank_Int .__num_ctx_breakpoints = -1 ∨
          (1 ≤ sX.regs.bank_Int .__num_ctx_breakpoints ∧
            sX.regs.bank_Int .__num_ctx_breakpoints ≤
              (if sX.regs.bank_Int .NUM_BREAKPOINTS = -1 then 2
               else sX.regs.bank_Int .NUM_BREAKPOINTS))
        rw [h2, h1]; exact hd3
    · exact hCX'.1.user.pmuCounters
    · have hd := hc.paMax
      have h1 := hIntX .__supported_pa_size
      unfold PAMaxWellFormed at hd ⊢
      simpa only [Register.__supported_pa_size, Regs.ref_Int, h1] using hd
    · have hd := hc.zeroBlock
      have h1 := hb64 .DCZID_EL0 (by decide) (by decide) (by decide) (by decide) (by decide)
      unfold ZeroBlockWellFormed at hd ⊢
      simpa only [Register.DCZID_EL0, Regs.ref_BitVec_64, hfeat, h1] using hd
    · have hd := hc.brbeRecords
      have h1 := hb64 .BRBIDR0_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
      unfold BrbeRecordsWellFormed at hd ⊢
      simpa only [Register.BRBIDR0_EL1, Regs.ref_BitVec_64, hfeat, h1] using hd
    · have hd := hc.rmeDependencies
      unfold RmeDependencies at hd ⊢; simpa only [hfeat] using hd
    · have hd := hc.encoding.res0Walk
      unfold Res0WalkWellFormed at hd ⊢
      simpa only [hfeat] using hd
    · have hd := hc.encoding.mairEncodings
      have m1 := hb64 .MAIR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have m2 := hb64 .MAIR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
      have m3 := hb64 .MAIR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
      unfold MairEncodingsWellFormed MairByteOk at hd ⊢
      simpa only [Register.MAIR_EL1, Register.MAIR_EL2, Register.MAIR_EL3, Regs.ref_BitVec_64,
        hfeat, m1, m2, m3] using hd
    · have hd := hc.encoding.gptConfig
      have g1 := hb64 .GPCCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
      unfold GptConfigWellFormed at hd ⊢
      simpa only [Register.GPCCR_EL3, Regs.ref_BitVec_64, hfeat, g1] using hd
    · have hd := hc.encoding.realmEL2
      unfold RealmEL2 at hd ⊢
      simpa only [hfeat] using hd
  exact ⟨{
    el0 := hCX'.1.user.el0
    aarch64 := hCX'.1.user.aarch64
    aa64el0 := hCX'.1.user.aa64el0
    seeLt := by omega
    seeGe := fun k hk => by rw [hfl] at hk; cases hk
    noAArch32Above := hCX'.1.user.noAArch32Above
    implementationParameters := hImplX
    securityEncoding := hCX'.1.user.securityEncoding
    census := hCensusX },
    halted_of_off_v2 hCX'.1.off, hCX', hMX⟩

end IsaWitness.Std.Cycle.Proof.S3V2
