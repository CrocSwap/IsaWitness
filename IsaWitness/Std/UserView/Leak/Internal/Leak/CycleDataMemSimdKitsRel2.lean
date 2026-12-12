/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemSimdKits
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemSimdKits
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKitsRel2
public import IsaWitness.Std.Kit.LoadStore.SIMDFP
public import IsaWitness.Std.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate
public import IsaWitness.Std.Kit.LoadStore.SIMDFPRegister
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPair
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore
public import IsaWitness.Std.Kit.LoadStore.SIMDStructure
public import IsaWitness.Std.Kit.LoadStore.SIMDStructurePost
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControlRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKitsRel2
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Kit.Memory.Internal.MpamASIMD

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemSimdKits`: Paired soundness for all ASIMD/FP memory `Prog` kits

Proves `ProgPairV2` for every ASIMD/FP memory `Prog` builder covering all 21 ASIMD/FP
`.explicitDataMem` forms:
- `SIMDFP` / `SIMDFPLoad`: `ldrVectorUProg`, `strVectorUProg`
- `SIMDFPImmediate`: `signedVectorProg`
- `SIMDFPRegister`: `registerVectorProg`
- `SIMDFPPair` / `SIMDFPPairLoad` / `SIMDFPPairStore`: `ldrVectorPairProg`, `strVectorPairProg`
- `SIMDStructure` / `SIMDStructurePost`: `structureProg`, `structurePostProg`
- `SIMDSingleStructure`: `singleStructureProg`
-/

namespace IsaWitness.Std.Leak.Rel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
open IsaWitness.Std.LdstKit

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## 1. `Undef.bool` determinism & non-user-content register agreement for SIMD/FP -/

theorem undef_det_bool :
    ∀ D l (a b : State) v1 v2, LowEq D a b →
      Undef.bool.run l a = .ok v1 a →
      Undef.bool.run l b = .ok v2 b → v1 = v2 := by
  intro D l a b v1 v2 hlow h1 h2
  have hcs : a.choiceState = b.choiceState := by
    have hr := hlow.rest; cases a; cases b; cases hr; rfl
  simp only [Undef.run, ArmFull.undefined_bool_at, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind,
    Pure.pure, EStateM.pure] at h1 h2
  cases h1; cases h2; rw [hcs]

private theorem uc_bank64_nonUser {r1 r2 : Regs} (h : UserContentRegsEq r1 r2)
    (k : Bank_BitVec_64) (h1 : k ≠ .TPIDR_EL0) (h2 : k ≠ .TPIDR2_EL0)
    (h3 : k ≠ .SPSR_EL1) (h4 : k ≠ .SPSR_EL2) :
    r1.bank_BitVec_64 k = r2.bank_BitVec_64 k := by
  have eq := congrArg (fun q : Regs => q.bank_BitVec_64 k) h
  simpa [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64, h1, h2, h3, h4] using eq.symm

private theorem uc_pstate_sm_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.PSTATE.SM = r2.PSTATE.SM := by
  have eq := congrArg (fun q : Regs => q.PSTATE.SM) h
  simpa [userContentOf] using eq.symm

private theorem uc_pstate_nrw_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.PSTATE.nRW = r2.PSTATE.nRW := by
  have eq := congrArg (fun q : Regs => q.PSTATE.nRW) h
  simpa [userContentOf] using eq.symm

private theorem uc_streaming_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    streaming r1 = streaming r2 := by
  simp only [streaming, uc_featureAt_eq .FEAT_SME h, uc_pstate_sm_eq h]

private theorem uc_el2At_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    el2At r1 = el2At r2 := (el2At_agree (uc_sysEq_sp h)).trans rfl

private theorem uc_el2Sites_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    el2Sites r1 = el2Sites r2 := (el2Sites_agree (uc_sysEq_sp h)).trans rfl

private theorem uc_hostAt_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    hostAt r1 = hostAt r2 := (hostAt_agree (uc_sysEq_sp h)).trans rfl

private theorem uc_hostSites_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    hostSites r1 = hostSites r2 := (hostSites_agree (uc_sysEq_sp h)).trans rfl

private theorem uc_hasEL3_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    hasEL3 r1 = hasEL3 r2 := (hasEL3_agree (uc_sysEq_sp h)).trans rfl

private theorem uc_el2TrapUsesFpen_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    el2TrapUsesFpen r1 = el2TrapUsesFpen r2 := by
  have hhcr : Register.HCR_EL2.get r1 = Register.HCR_EL2.get r2 := by
    simpa [Register.HCR_EL2, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .HCR_EL2 (by decide) (by decide) (by decide) (by decide)
  simp only [el2TrapUsesFpen, uc_featureAt_eq .FEAT_VHE h, hhcr]

private theorem uc_fullA64Plan_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    fullA64Plan r1 = fullA64Plan r2 := by
  have h1 : Register.SMCR_EL1.get r1 = Register.SMCR_EL1.get r2 := by
    simpa [Register.SMCR_EL1, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .SMCR_EL1 (by decide) (by decide) (by decide) (by decide)
  have h2 : Register.SMCR_EL2.get r1 = Register.SMCR_EL2.get r2 := by
    simpa [Register.SMCR_EL2, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .SMCR_EL2 (by decide) (by decide) (by decide) (by decide)
  have h3 : Register.SMCR_EL3.get r1 = Register.SMCR_EL3.get r2 := by
    simpa [Register.SMCR_EL3, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .SMCR_EL3 (by decide) (by decide) (by decide) (by decide)
  unfold fullA64Plan fullA64El1 fullA64El2 fullA64El3
  rw [uc_featureAt_eq .FEAT_SME_FA64 h, uc_hostAt_eq h, uc_hostSites_eq h,
    uc_el2At_eq h, uc_el2Sites_eq h, uc_hasEL3_eq h, h1, h2, h3]

private theorem uc_mpamASIMD_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    mpamASIMD0 r1 = mpamASIMD0 r2 ∧ mpamASIMD0Sites r1 = mpamASIMD0Sites r2 := by
  have he := uc_sysEq_sp h
  have hsm := uc_streaming_eq h
  have hmpamsm : Register.MPAMSM_EL1.get r1 = Register.MPAMSM_EL1.get r2 := by
    simpa [Register.MPAMSM_EL1, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .MPAMSM_EL1 (by decide) (by decide) (by decide) (by decide)
  have hvp : ∀ st el, vectorPartidOf st el r1 = vectorPartidOf st el r2 := fun st el => by
    have hp : partidOf el r1 = partidOf el r2 := (partidOf_agree he el).trans rfl; simp only [vectorPartidOf, hmpamsm, hp]
  have hvpmg : ∀ st el, vectorPmgOf st el r1 = vectorPmgOf st el r2 := fun st el => by
    have hp : pmgOf el r1 = pmgOf el r2 := (pmgOf_agree he el).trans rfl; simp only [vectorPmgOf, hmpamsm, hp]
  have hmidr : mpamidr r1 = mpamidr r2 := (mpamidr_agree he).trans rfl
  have hvis : ∀ el, isVirtual el r1 = isVirtual el r2 := fun el => (isVirtual_agree he el).trans rfl
  have hvisS : isVirtualSites r1 = isVirtualSites r2 := (isVirtualSites_agree he).trans rfl
  have hmv : ∀ v, mapV r1 v = mapV r2 v := fun v => (mapV_agree he v).trans rfl
  have hmvS : ∀ v, mapVSites r1 v = mapVSites r2 v := fun v => (mapVSites_agree he v).trans rfl
  have hel2S : el2Sites r1 = el2Sites r2 := uc_el2Sites_eq h
  have heff : effEL r1 = effEL r2 := (effEL_agree he).trans rfl
  have hgvp : ∀ st el, genVectorPartid st el r1 = genVectorPartid st el r2 := fun st el => by
    simp only [genVectorPartid, hvp st el, hmidr, hvis el, hmv]
  have hgvpS : ∀ st el, genVectorPartidSites st el r1 = genVectorPartidSites st el r2 := fun st el => by
    simp only [genVectorPartidSites, hvp st el, hel2S, hmidr, hvisS, hvis el, hmvS]
  have hgvpmg : ∀ st el perr, genVectorPmg st el perr r1 = genVectorPmg st el perr r2 := fun st el perr => by
    simp only [genVectorPmg, hvpmg st el, hmidr]
  have hgvM : ∀ st p, genVectorMpam st r1 p = genVectorMpam st r2 p := fun st p => by
    simp only [genVectorMpam, heff, hgvp, hgvpmg]
  have hgvMS : ∀ st, genVectorMpamSites st r1 = genVectorMpamSites st r2 := fun st => by
    have hgps : ∀ b, genPmgSites b r1 = genPmgSites b r2 := fun b => (genPmgSites_agree he b).trans rfl
    simp only [genVectorMpamSites, hel2S, heff, hgvpS, hgvp, hgps]
  constructor
  · have h1 : defaultFirst r1 = defaultFirst r2 := (defaultFirst_agree he).trans rfl
    have h2 : p0 r1 = p0 r2 := (p0_agree he).trans rfl
    have h3 : sdefltOn r1 = sdefltOn r2 := (sdefltOn_agree he).trans rfl
    have h4 : sdeflt r1 = sdeflt r2 := (sdeflt_agree he).trans rfl
    have h5 : p2 r1 = p2 r2 := (p2_agree he).trans rfl
    have h6 : mpamEnabled r1 = mpamEnabled r2 := (mpamEnabled_agree he).trans rfl
    simp only [mpamASIMD0, h1, h2, h3, h4, h5, h6, hsm, hgvM]
  · have h0 : security0Sites r1 = security0Sites r2 := (security0Sites_agree he).trans rfl
    have h1 : defaultFirst r1 = defaultFirst r2 := (defaultFirst_agree he).trans rfl
    have h2 : p1Sites r1 = p1Sites r2 := (p1Sites_agree he).trans rfl
    have h3 : sdefltOn r1 = sdefltOn r2 := (sdefltOn_agree he).trans rfl
    have h4 : sdeflt r1 = sdeflt r2 := (sdeflt_agree he).trans rfl
    have h5 : mpamEnabled r1 = mpamEnabled r2 := (mpamEnabled_agree he).trans rfl
    simp only [mpamASIMD0Sites, h0, h1, h2, h3, h4, h5, hsm, hgvMS]

private theorem uc_accASIMD_and_sites_eq (op : MemOp) (nt tc : Bool) (seed : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accASIMD0 op nt tc seed r1 = accASIMD0 op nt tc seed r2 ∧
    accVectorSites r1 = accVectorSites r2 := by
  have he := uc_sysEq_sp h
  obtain ⟨hm, hms⟩ := uc_mpamASIMD_eq h
  have hs0 : security0 r1 = security0 r2 := (security0_agree he).trans rfl
  have hs0s : security0Sites r1 = security0Sites r2 := (security0Sites_agree he).trans rfl
  exact ⟨by simp only [accASIMD0, uc_pstate_el_eq h, hs0, hm, uc_streaming_eq h, uc_tmeFlag_eq h],
         by simp only [accVectorSites, hs0s, hms]⟩

/-! ## 2. `checkFpen`, `checkAdvSimd`, `accASIMDProg`, `SimdReg.writeV`, `speSIMDFPTail` -/

private theorem fpTrap_noOk (el : BitVec 2) (s u : State) : (fpTrap el).run s ≠ .ok () u := by
  rw [fpTrap_result]
  obtain ⟨e, s', he⟩ := (ae_fpTrap el).err s
  rw [he]; intro h; cases h

private theorem enterStreamingTrap_noOk (el : BitVec 2) (s u : State) :
    (enterStreamingTrap el).run s ≠ .ok () u := by
  rw [streamingTrap_entry_model s el]
  obtain ⟨e, s', he⟩ := (ae_take el (syndrome s).1 s.regs._PC 0).err (syndrome s).2
  rw [he]; intro h; cases h

private theorem streamingTrap_noOk (s u : State) : streamingTrap.run s ≠ .ok () u := by
  unfold streamingTrap
  rw [askEL2_run]
  by_cases h2 : el2At s.regs = true
  · simp only [h2, ↓reduceIte, testRegs, Prog.run_test]
    split
    · exact enterStreamingTrap_noOk EL2 _ u
    · exact enterStreamingTrap_noOk EL1 _ u
  · simp only [h2]
    exact enterStreamingTrap_noOk EL1 _ u

private theorem bumpsState_mem (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).mem = s.mem := by
  induction sites generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (bumpState a s)

private theorem bumpsState_events (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).events = s.events := by
  induction sites generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (bumpState a s)

private theorem lowEq_bumpsState {D : Nat → Prop} (sites : List Nat) {s1 s2 : State}
    (hlow : LowEq D s1 s2) : LowEq D (BtiStep.bumpsState sites s1) (BtiStep.bumpsState sites s2) := by
  induction sites generalizing s1 s2 with
  | nil => exact hlow
  | cons a l ih => exact ih (lowEq_bump a hlow)

private theorem pr_bumpsState (sites : List Nat) {p : Prog} (hp : ProgReach p)
    (s t : State) (hent : DataMemFormEntry s) (h : p.run (BtiStep.bumpsState sites s) = .ok () t) :
    DataMemStepReach s t ∧ EventsPrefix s t := by
  have hstep : DataMemStep s (BtiStep.bumpsState sites s) :=
    .inl (.pure_rm (BtiStep.bumpsState_regs sites s) (bumpsState_mem sites s) (bumpsState_events sites s))
  obtain ⟨hr, hpre⟩ := hp (BtiStep.bumpsState sites s) t (hent.afterReach (.step hstep (.refl _))) h
  exact ⟨.step hstep hr, by rw [EventsPrefix, bumpsState_events] at hpre; exact hpre⟩

private theorem pp_bumpsState_eq {sites1 sites2 : List Nat} (heq : sites1 = sites2)
    {p1 p2 : Prog} (hp : ProgPairV2 p1 p2)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hent1 : DataMemFormEntry s1) (hent2 : DataMemFormEntry s2) (hlow : LowEq D s1 s2)
    (h1 : p1.run (BtiStep.bumpsState sites1 s1) = .ok () t1)
    (h2 : p2.run (BtiStep.bumpsState sites2 s2) = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
    LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  subst heq
  have hstep1 : DataMemStep s1 (BtiStep.bumpsState sites1 s1) :=
    .inl (.pure_rm (BtiStep.bumpsState_regs sites1 s1) (bumpsState_mem sites1 s1) (bumpsState_events sites1 s1))
  have hstep2 : DataMemStep s2 (BtiStep.bumpsState sites1 s2) :=
    .inl (.pure_rm (BtiStep.bumpsState_regs sites1 s2) (bumpsState_mem sites1 s2) (bumpsState_events sites1 s2))
  have hd1 : eventDelta s1 t1 = eventDelta (BtiStep.bumpsState sites1 s1) t1 := by
    simp [eventDelta, bumpsState_events]
  have hd2 : eventDelta s2 t2 = eventDelta (BtiStep.bumpsState sites1 s2) t2 := by
    simp [eventDelta, bumpsState_events]
  rw [hd1] at hpub hva ⊢; rw [hd2] at hva ⊢
  exact hp D _ _ t1 t2 (hent1.afterReach (.step hstep1 (.refl _)))
    (hent2.afterReach (.step hstep2 (.refl _))) (lowEq_bumpsState sites1 hlow) h1 h2 hpub hva

theorem pr_checkEL3 {p : Prog} (hp : ProgReach p) : ProgReach (checkEL3 p) := by
  unfold checkEL3 testRegs
  refine pr_test _ (pr_test _ pr_raise (fun s t _ h => (fpTrap_noOk EL3 s t h).elim)) hp

theorem pp_checkEL3 {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (checkEL3 p1) (checkEL3 p2) := by
  unfold checkEL3 testRegs
  refine pp_test_noOk_t _ _ (fun s u h => ?_) (fun s u h => ?_) hp
  · rw [Prog.run_test] at h; split at h
    · rw [Prog.run_raise] at h; cases h
    · exact fpTrap_noOk EL3 s u h
  · rw [Prog.run_test] at h; split at h
    · rw [Prog.run_raise] at h; cases h
    · exact fpTrap_noOk EL3 s u h

theorem pr_checkCptr {p : Prog} (hp : ProgReach p) : ProgReach (checkCptr p) := by
  intro s t hent h
  unfold checkCptr at h; rw [askEL2_run] at h
  refine pr_bumpsState (el2Sites s.regs) ?_ s t hent h
  unfold afterEL2Query
  cases el2At s.regs
  · exact pr_checkEL3 hp
  · unfold testRegs
    refine pr_test _ (pr_bump 2416 (pr_test _ (fun s u _ h => (fpTrap_noOk EL2 s u h).elim) (pr_checkEL3 hp)))
      (pr_test _ (fun s u _ h => (fpTrap_noOk EL2 s u h).elim) (pr_checkEL3 hp))

theorem pp_checkCptr {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (checkCptr p1) (checkCptr p2) := by
  intro D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  unfold checkCptr at h1 h2; rw [askEL2_run] at h1 h2
  have hel2 := uc_el2At_eq hlow.regs
  have hsites := uc_el2Sites_eq hlow.regs
  rw [← hel2] at h2
  refine pp_bumpsState_eq hsites ?_ D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  unfold afterEL2Query
  cases el2At s1.regs
  · exact pp_checkEL3 hp
  · unfold testRegs
    refine pp_test_pub (fun _ _ hab => uc_el2TrapUsesFpen_eq hab)
      (pp_bump 2416 (pp_test_noOk_t _ _ (fpTrap_noOk EL2) (fpTrap_noOk EL2) (pp_checkEL3 hp)))
      (pp_test_noOk_t _ _ (fpTrap_noOk EL2) (fpTrap_noOk EL2) (pp_checkEL3 hp))

theorem pr_checkFpen {p : Prog} (hp : ProgReach p) : ProgReach (checkFpen p) := by
  intro s t hent h
  unfold checkFpen at h; rw [askHost_run] at h
  refine pr_bumpsState (hostSites s.regs) ?_ s t hent h
  cases hostAt s.regs
  · unfold testRegs
    exact pr_bump 2417 (pr_test _ (fun s u _ h => (fpTrap_noOk EL1 s u h).elim) (pr_checkCptr hp))
  · exact pr_checkCptr hp

theorem pp_checkFpen {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (checkFpen p1) (checkFpen p2) := by
  intro D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  unfold checkFpen at h1 h2; rw [askHost_run] at h1 h2
  have hhost := uc_hostAt_eq hlow.regs
  have hsites := uc_hostSites_eq hlow.regs
  rw [← hhost] at h2
  refine pp_bumpsState_eq hsites ?_ D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  cases hostAt s1.regs
  · unfold testRegs
    exact pp_bump 2417 (pp_test_noOk_t _ _ (fpTrap_noOk EL1) (fpTrap_noOk EL1) (pp_checkCptr hp))
  · exact pp_checkCptr hp

theorem pr_checkStreaming {p : Prog} (hp : ProgReach p) : ProgReach (checkStreaming p) := by
  unfold checkStreaming testRegs
  refine pr_test _ ?_ hp
  intro s t hent h
  rw [askFullA64_run] at h
  refine pr_bumpsState (fullA64Plan s.regs).2 ?_ s t hent h
  cases (fullA64Plan s.regs).1
  · exact fun u v _ hv => (streamingTrap_noOk u v hv).elim
  · exact hp

theorem pp_checkStreaming {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (checkStreaming p1) (checkStreaming p2) := by
  unfold checkStreaming testRegs
  refine pp_test_pub (fun _ _ hab => uc_streaming_eq hab) ?_ hp
  intro D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  rw [askFullA64_run] at h1 h2
  have hplan := uc_fullA64Plan_eq hlow.regs
  rw [← hplan] at h2
  refine pp_bumpsState_eq rfl ?_ D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  cases (fullA64Plan s1.regs).1
  · exact fun _ a _ u _ _ _ _ o1 _ _ _ => (streamingTrap_noOk a u o1).elim
  · exact hp

theorem pr_checkAdvSimd {p : Prog} (hp : ProgReach p) : ProgReach (checkAdvSimd p) :=
  pr_checkFpen (pr_checkStreaming hp)

theorem pp_checkAdvSimd {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (checkAdvSimd p1) (checkAdvSimd p2) :=
  pp_checkFpen (pp_checkStreaming hp)

theorem pr_accASIMDProg (memop : MemOp) (nt tc : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ProgReach (k acc)) :
    ProgReach (accASIMDProg memop nt tc k) := by
  unfold accASIMDProg
  refine pr_choose 769 (.model .AccessDescriptor) adDraw_pure fun D => pr_skip _ ?_
  exact fun s t hent h => by
    rw [Prog.run_peek] at h
    exact hk (accASIMD0 memop nt tc D s.regs) hent.release.ctrl.atEL0 (accASIMD0_release memop nt tc D hent.release.ctrl) s t hent h

theorem pp_accASIMDProg (memop : MemOp) (nt tc : Bool) {k1 k2 : AccessDescriptor → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ProgPairV2 (k1 acc) (k2 acc)) :
    ProgPairV2 (accASIMDProg memop nt tc k1) (accASIMDProg memop nt tc k2) := by
  unfold accASIMDProg
  refine pp_choose 769 (.model .AccessDescriptor) adDraw_pure undef_det_accessDescriptor fun D =>
    pp_skip (fun _ _ h => (uc_accASIMD_and_sites_eq memop nt tc D h).2) ?_
  exact fun D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    have heq := (uc_accASIMD_and_sites_eq memop nt tc D hlow.regs).1
    rw [← heq] at h2
    exact hk (accASIMD0 memop nt tc D s1.regs) hent1.release.ctrl.atEL0 (accASIMD0_release memop nt tc D hent1.release.ctrl)
      D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pr_speSIMDFPTail : ProgReach speSIMDFPTail := by
  unfold speSIMDFPTail
  exact pr_test_false_of_entry _ (fun s h => h.release.ctrl.speNotInFlight) pr_done

theorem pp_speSIMDFPTail : ProgPairV2 speSIMDFPTail speSIMDFPTail := by
  unfold speSIMDFPTail
  exact pp_test_false_of_entry (fun s h => h.release.ctrl.speNotInFlight)
    (fun _ _ h => uc_speInFlight_eq h) pp_done

private theorem zFp_user (i : Fin 32) : ∀ l ∈ ([Loc.z i] : Footprint), isUserContentFootprintLoc l = true := by
  intro l hl; simp only [List.mem_singleton] at hl; subst hl; rfl

private theorem uc_lengthSites_eq (stream : Bool) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    lengthSites stream r1 = lengthSites stream r2 := by
  simp only [lengthSites, uc_hostSites_eq h, uc_hostAt_eq h, uc_el2Sites_eq h]

private theorem uc_activePlan_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    activePlan r1 = activePlan r2 := by
  have h1 : Register.CPACR_EL1.get r1 = Register.CPACR_EL1.get r2 := by
    simpa [Register.CPACR_EL1, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .CPACR_EL1 (by decide) (by decide) (by decide) (by decide)
  have h2 : Register.CPTR_EL2.get r1 = Register.CPTR_EL2.get r2 := by
    simpa [Register.CPTR_EL2, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .CPTR_EL2 (by decide) (by decide) (by decide) (by decide)
  have h3 : Register.CPTR_EL3.get r1 = Register.CPTR_EL3.get r2 := by
    simpa [Register.CPTR_EL3, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .CPTR_EL3 (by decide) (by decide) (by decide) (by decide)
  have h4 : Register.HCR_EL2.get r1 = Register.HCR_EL2.get r2 := by
    simpa [Register.HCR_EL2, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .HCR_EL2 (by decide) (by decide) (by decide) (by decide)
  have h5 : Register.SCR_EL3.get r1 = Register.SCR_EL3.get r2 := by
    simpa [Register.SCR_EL3, Regs.ref_BitVec_64] using
      uc_bank64_nonUser h .SCR_EL3 (by decide) (by decide) (by decide) (by decide)
  have hsel2 : secureEL2 r1 = secureEL2 r2 := (secureEL2_agree (uc_sysEq_sp h)).trans rfl
  have hel2 : hasEL2 r1 = hasEL2 r2 := (hasEL2_agree (uc_sysEq_sp h)).trans rfl
  have hhb : hostBits r1 = hostBits r2 := (hostBits_agree (uc_sysEq_sp h)).trans rfl
  have hsb : secureBelow r1 = secureBelow r2 := by
    simp only [secureBelow, uc_hasEL3_eq h, hel2, h5, hsel2]
  simp only [activePlan, enabledPlan, el0Sites, el0A32, el1Blocked, el2Blocked, el3Blocked,
    uc_streaming_eq h, show ∀ f, featureAt r1 f = featureAt r2 f from fun f => uc_featureAt_eq f h,
    uc_pstate_nrw_eq h, uc_el2TrapUsesFpen_eq h, uc_hostAt_eq h, uc_hostSites_eq h,
    uc_el2At_eq h, uc_el2Sites_eq h, uc_hasEL3_eq h, hel2, hhb, h1, h2, h3, h4, h5, hsel2, hsb]

private theorem storeWith_run_ok {n : Nat} (i : Fin 32) (f : State → BitVec n) (vlen : Regs → Int)
    (s u : State) (h : (SimdReg.storeWith i f vlen).run s = .ok () u) :
    ∃ (_z : Bool) (g : Regs → Regs),
      Footprint.Frames [Loc.z i] g ∧
      u = { bumpState 514 s with regs := g (bumpState 514 s).regs } := by
  unfold SimdReg.storeWith at h
  rw [Prog.run_choose] at h
  obtain ⟨z, hz⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
  rw [hz] at h
  dsimp only [Prog.run, Pure.pure, EStateM.pure] at h
  cases h
  exact ⟨z, fun r => SimdReg.updateZ i (SimdReg.updatedZValue r._Z[i] (f (bumpState 514 s)) (vlen r) z) r,
    fun r => SimdReg.updateZ_frames i (SimdReg.updatedZValue r._Z[i] (f (bumpState 514 s)) (vlen r) z) r, rfl⟩

theorem pr_writeV_thenProg {n : Nat} (i : Fin 32) (val : Regs → BitVec n) {k : Prog}
    (hk : ProgReach k) : ProgReach ((SimdReg.writeV i val).thenProg k) := by
  intro s t hent h
  rw [Prog.thenProg_run] at h
  simp only [Bind.bind, EStateM.bind] at h
  cases hw : (SimdReg.writeV i val).run s with
  | error _ _ => rw [hw] at h; cases h
  | ok _ u =>
    rw [hw] at h
    unfold SimdReg.writeV testRegs at hw; dsimp only at hw; rw [Prog.run_test] at hw
    have go : ∀ st : Bool, (lengthSetup st (askEnabled fun enabled =>
        SimdReg.storeWith i (fun s => val s.regs) (fun r => if enabled then lengthAt r else 128))).run s = .ok () u →
        DataMemStepReach s u ∧ u.events = s.events := fun st hst => by
      rw [lengthSetup_run, askEnabled_run] at hst
      let l1 := lengthSites st s.regs
      let l2 := (activePlan (BtiStep.bumpsState l1 s).regs).2
      let b := BtiStep.bumpsState l2 (BtiStep.bumpsState l1 s)
      obtain ⟨_, g, hfr, rfl⟩ := storeWith_run_ok i _ _ b u hst
      have h1 : DataMemStep s (BtiStep.bumpsState l1 s) := .inl (.pure_rm (BtiStep.bumpsState_regs l1 s) (bumpsState_mem l1 s) (bumpsState_events l1 s))
      have h2 : DataMemStep (BtiStep.bumpsState l1 s) b := .inl (.pure_rm (BtiStep.bumpsState_regs l2 _) (bumpsState_mem l2 _) (bumpsState_events l2 _))
      have h3 : DataMemStep b (bumpState 514 b) := .inl (.pure_rm rfl rfl (by first | assumption | rfl))
      have h4 : DataMemStep (bumpState 514 b) { bumpState 514 b with regs := g (bumpState 514 b).regs } :=
        .inr (.inl ⟨rfl, [.z i], g, hfr, zFp_user i, rfl⟩)
      refine ⟨.step h1 (.step h2 (.step h3 (.step h4 (.refl _)))), ?_⟩
      simp [b, bumpState, bumpsState_events]
    have step : DataMemStepReach s u ∧ u.events = s.events := by
      split at hw
      · exact go true hw
      · exact go false hw
    obtain ⟨hrk, hpk⟩ := hk u t (hent.afterReach step.1) h
    exact ⟨step.1.trans hrk, by rw [EventsPrefix, step.2] at hpk; exact hpk⟩

theorem pp_writeV_thenProg {n : Nat} (i : Fin 32) (val1 val2 : Regs → BitVec n) {k1 k2 : Prog}
    (hk : ProgPairV2 k1 k2) :
    ProgPairV2 ((SimdReg.writeV i val1).thenProg k1) ((SimdReg.writeV i val2).thenProg k2) := by
  intro D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  rw [Prog.thenProg_run] at h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hw1 : (SimdReg.writeV i val1).run s1 with
  | error _ _ => rw [hw1] at h1; cases h1
  | ok _ u1 =>
    cases hw2 : (SimdReg.writeV i val2).run s2 with
    | error _ _ => rw [hw2] at h2; cases h2
    | ok _ u2 =>
      rw [hw1] at h1; rw [hw2] at h2
      unfold SimdReg.writeV testRegs at hw1 hw2; dsimp only at hw1 hw2; rw [Prog.run_test] at hw1 hw2
      rw [← uc_streaming_eq hlow.regs] at hw2
      have go : ∀ st : Bool,
          (lengthSetup st (askEnabled fun enabled =>
            SimdReg.storeWith i (fun s => val1 s.regs) (fun r => if enabled then lengthAt r else 128))).run s1 = .ok () u1 →
          (lengthSetup st (askEnabled fun enabled =>
            SimdReg.storeWith i (fun s => val2 s.regs) (fun r => if enabled then lengthAt r else 128))).run s2 = .ok () u2 →
          DataMemStepReach s1 u1 ∧ DataMemStepReach s2 u2 ∧
            u1.events = s1.events ∧ u2.events = s2.events ∧ LowEq D u1 u2 := fun st o1 o2 => by
        rw [lengthSetup_run, askEnabled_run] at o1 o2
        have hls := uc_lengthSites_eq st hlow.regs
        rw [← hls] at o2
        have hap : activePlan (BtiStep.bumpsState (lengthSites st s1.regs) s1).regs =
            activePlan (BtiStep.bumpsState (lengthSites st s1.regs) s2).regs := by
          rw [BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]; exact uc_activePlan_eq hlow.regs
        rw [← hap] at o2
        let l1 := lengthSites st s1.regs
        let l2 := (activePlan (BtiStep.bumpsState l1 s1).regs).2
        let b1 := BtiStep.bumpsState l2 (BtiStep.bumpsState l1 s1)
        let b2 := BtiStep.bumpsState l2 (BtiStep.bumpsState l1 s2)
        obtain ⟨_, g1, hfr1, hu1⟩ := storeWith_run_ok i _ _ b1 u1 o1
        obtain ⟨_, g2, hfr2, hu2⟩ := storeWith_run_ok i _ _ b2 u2 o2
        subst hu1; subst hu2
        have hlowB : LowEq D b1 b2 := lowEq_bumpsState l2 (lowEq_bumpsState l1 hlow)
        have hr1 : DataMemStepReach s1 { bumpState 514 b1 with regs := g1 (bumpState 514 b1).regs } :=
          .step (show DataMemStep s1 (BtiStep.bumpsState l1 s1) from .inl (.pure_rm (BtiStep.bumpsState_regs l1 s1) (bumpsState_mem l1 s1) (bumpsState_events l1 s1)))
            (.step (show DataMemStep (BtiStep.bumpsState l1 s1) b1 from .inl (.pure_rm (BtiStep.bumpsState_regs l2 _) (bumpsState_mem l2 _) (bumpsState_events l2 _)))
              (.step (show DataMemStep b1 (bumpState 514 b1) from .inl (.pure_rm rfl rfl (by first | assumption | rfl)))
                (.step (show DataMemStep (bumpState 514 b1) { bumpState 514 b1 with regs := g1 (bumpState 514 b1).regs } from
                  .inr (.inl ⟨rfl, [.z i], g1, hfr1, zFp_user i, rfl⟩)) (.refl _))))
        have hr2 : DataMemStepReach s2 { bumpState 514 b2 with regs := g2 (bumpState 514 b2).regs } :=
          .step (show DataMemStep s2 (BtiStep.bumpsState l1 s2) from .inl (.pure_rm (BtiStep.bumpsState_regs l1 s2) (bumpsState_mem l1 s2) (bumpsState_events l1 s2)))
            (.step (show DataMemStep (BtiStep.bumpsState l1 s2) b2 from .inl (.pure_rm (BtiStep.bumpsState_regs l2 _) (bumpsState_mem l2 _) (bumpsState_events l2 _)))
              (.step (show DataMemStep b2 (bumpState 514 b2) from .inl (.pure_rm rfl rfl (by first | assumption | rfl)))
                (.step (show DataMemStep (bumpState 514 b2) { bumpState 514 b2 with regs := g2 (bumpState 514 b2).regs } from
                  .inr (.inl ⟨rfl, [.z i], g2, hfr2, zFp_user i, rfl⟩)) (.refl _))))
        exact ⟨hr1, hr2, by simp [b1, bumpState, bumpsState_events], by simp [b2, bumpState, bumpsState_events],
          lowEq_setRegs_user hfr1 hfr2 (zFp_user i) (zFp_user i) (lowEq_bump 514 hlowB)⟩
      have step : DataMemStepReach s1 u1 ∧ DataMemStepReach s2 u2 ∧
          u1.events = s1.events ∧ u2.events = s2.events ∧ LowEq D u1 u2 := by
        by_cases hs : streaming s1.regs = true
        · simp only [hs, ↓reduceIte] at hw1 hw2; exact go true hw1 hw2
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw1 hw2; exact go false hw1 hw2
      have hd1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, step.2.2.1]
      have hd2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, step.2.2.2.1]
      rw [hd1] at hpub hva ⊢; rw [hd2] at hva ⊢
      exact hk D u1 u2 t1 t2 (hent1.afterReach step.1) (hent2.afterReach step.2.1)
        step.2.2.2.2 h1 h2 hpub hva

/-! ## 3. ASIMD/FP `Prog` kit theorems (Single, Immediate, Register, Pair, Structure, SingleStructure) -/

theorem pr_vectorPairExit (mode : VectorPairAddressing) (rn : BitVec 5) (addr : BitVec 64) :
    ProgReach (vectorPairExit mode rn addr) := by
  unfold vectorPairExit; split
  · split
    · exact pr_setSP addr pr_speSIMDFPTail
    · exact pr_setX rn addr pr_speSIMDFPTail
  · exact pr_speSIMDFPTail

theorem pp_vectorPairExit (mode : VectorPairAddressing) (rn : BitVec 5) (addr1 addr2 : BitVec 64) :
    ProgPairV2 (vectorPairExit mode rn addr1) (vectorPairExit mode rn addr2) := by
  unfold vectorPairExit; split
  · split
    · exact pp_setSP addr1 addr2 pp_speSIMDFPTail
    · exact pp_setX rn addr1 addr2 pp_speSIMDFPTail
  · exact pp_speSIMDFPTail

theorem pr_loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k : Prog} (hk : ProgReach k) :
    ProgReach (loadVectorThen size rt addr acc k) := by
  unfold loadVectorThen
  exact pr_call_mem_read addr size.bytes acc hel hrel fun v => pr_writeV_thenProg rt _ hk

theorem pp_loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr1 addr2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k1 k2 : Prog} (hr1 : ProgReach k1) (hr2 : ProgReach k2) (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (loadVectorThen size rt addr1 acc k1) (loadVectorThen size rt addr2 acc k2) := by
  unfold loadVectorThen
  exact pp_call_mem_read addr1 addr2 size.bytes acc hel hrel
    (fun v => pr_writeV_thenProg rt _ hr1) (fun v => pr_writeV_thenProg rt _ hr2)
    (fun _ v1 v2 => pp_writeV_thenProg rt _ _ hk)

theorem pr_storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k : Prog} (hk : ProgReach k) :
    ProgReach (storeVectorThen size rt addr acc k) := by
  unfold storeVectorThen
  exact pr_peek _ fun v => pr_call_mem_write addr size.bytes acc v hel hrel (fun _ => hk)

theorem pp_storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr1 addr2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k1 k2 : Prog} (hr1 : ProgReach k1) (hr2 : ProgReach k2) (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (storeVectorThen size rt addr1 acc k1) (storeVectorThen size rt addr2 acc k2) := by
  unfold storeVectorThen
  exact pp_peek_any _ _ fun v1 v2 =>
    pp_call_mem_write addr1 addr2 size.bytes acc v1 v2 hel hrel (fun _ => hr1) (fun _ => hr2) (fun _ => hk)

theorem pp_vectorImmediatePrefix (first second : Nat) (op : MemOp) (rn : BitVec 5) (tc : Bool)
    {k1 k2 : AccessDescriptor → BitVec 64 → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ∀ a1 a2, ProgPairV2 (k1 acc a1) (k2 acc a2)) :
    ProgPairV2 (vectorImmediatePrefix first second op rn tc k1)
      (vectorImmediatePrefix first second op rn tc k2) := by
  unfold vectorImmediatePrefix vectorMemoryBaseProg
  exact pp_checkFpen (pp_bump first (pp_bump second
    (pp_accASIMDProg op false tc fun acc hel hrel => pp_baseProg rn (hk acc hel hrel))))

theorem ldrVectorUProg_pair (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) :
    ProgPairV2 (ldrVectorUProg size rn rt offset) (ldrVectorUProg size rn rt offset) := by
  unfold ldrVectorUProg vectorUnsignedPrefix loadVector
  exact pp_vectorImmediatePrefix 4460 4461 .MemOp_LOAD rn _ fun acc hel hrel a1 a2 =>
    pp_loadVectorThen size rt (a1 + offset) (a2 + offset) acc hel hrel
      pr_speSIMDFPTail pr_speSIMDFPTail pp_speSIMDFPTail

theorem strVectorUProg_pair (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) :
    ProgPairV2 (strVectorUProg size rn rt offset) (strVectorUProg size rn rt offset) := by
  unfold strVectorUProg vectorUnsignedPrefix storeVector
  exact pp_vectorImmediatePrefix 4460 4461 .MemOp_STORE rn _ fun acc hel hrel a1 a2 =>
    pp_storeVectorThen size rt (a1 + offset) (a2 + offset) acc hel hrel
      pr_speSIMDFPTail pr_speSIMDFPTail pp_speSIMDFPTail

theorem signedVectorProg_pair (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    ProgPairV2 (signedVectorProg mode size load rn rt offset)
      (signedVectorProg mode size load rn rt offset) := by
  unfold signedVectorProg
  refine pp_vectorImmediatePrefix mode.first mode.second _ rn _ fun acc hel hrel a1 a2 => ?_
  cases load
  · exact pp_storeVectorThen size rt _ _ acc hel hrel
      (pr_vectorPairExit mode.addressing rn _) (pr_vectorPairExit mode.addressing rn _)
      (pp_vectorPairExit mode.addressing rn _ _)
  · exact pp_loadVectorThen size rt _ _ acc hel hrel
      (pr_vectorPairExit mode.addressing rn _) (pr_vectorPairExit mode.addressing rn _)
      (pp_vectorPairExit mode.addressing rn _ _)

theorem registerVectorProg_pair (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5)
    (rt : Fin 32) (ext : ExtendType) (scaled : Bool) :
    ProgPairV2 (registerVectorProg size load rn rm rt ext scaled)
      (registerVectorProg size load rn rm rt ext scaled) := by
  unfold registerVectorProg loadVector storeVector
  refine pp_peek_any _ _ fun off1 off2 =>
    pp_bumps Forms.AddSubExtend.extendSites
      (pp_vectorImmediatePrefix 4578 4579 _ rn true fun acc hel hrel a1 a2 => ?_)
  cases load
  · exact pp_storeVectorThen size rt (a1 + off1) (a2 + off2) acc hel hrel
      pr_speSIMDFPTail pr_speSIMDFPTail pp_speSIMDFPTail
  · exact pp_loadVectorThen size rt (a1 + off1) (a2 + off2) acc hel hrel
      pr_speSIMDFPTail pr_speSIMDFPTail pp_speSIMDFPTail

theorem pp_pairPrefix (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    {k1 k2 : AccessDescriptor → BitVec 64 → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ∀ a1 a2, ProgPairV2 (k1 acc a1) (k2 acc a2)) :
    ProgPairV2 (pairPrefix mode op rn k1) (pairPrefix mode op rn k2) := by
  unfold pairPrefix
  exact pp_checkFpen (pp_bumps mode.sites
    (pp_accASIMDProg op mode.nonTemp _ fun acc hel hrel => pp_baseProg rn (hk acc hel hrel)))

theorem ldrVectorPairProg_pair (mode : VectorPairAddressing) (size : VectorPairSize)
    (rn : BitVec 5) (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) :
    ProgPairV2 (ldrVectorPairProg mode size rn rt rt2 offset unknown)
      (ldrVectorPairProg mode size rn rt rt2 offset unknown) := by
  unfold ldrVectorPairProg
  refine pp_pairPrefix mode .MemOp_LOAD rn fun acc hel hrel a1 a2 => ?_
  unfold readVectorPair
  have pr_tail : ∀ l r a, ProgReach (pairUnknown size.transfer unknown l r fun v w =>
      writeVectorPair rt rt2 v w (vectorPairExit mode rn a)) := fun l r a => by
    unfold pairUnknown writeVectorPair
    split
    · exact pr_choose 6 (.bits size.transfer.bits) trivial fun _ =>
        pr_choose 6 (.bits size.transfer.bits) trivial fun _ =>
          pr_writeV_thenProg rt _ (pr_writeV_thenProg rt2 _ (pr_vectorPairExit mode rn a))
    · exact pr_writeV_thenProg rt _ (pr_writeV_thenProg rt2 _ (pr_vectorPairExit mode rn a))
  have pp_tail : ∀ l1 r1 l2 r2 a1 a2, ProgPairV2
      (pairUnknown size.transfer unknown l1 r1 fun v w =>
        writeVectorPair rt rt2 v w (vectorPairExit mode rn a1))
      (pairUnknown size.transfer unknown l2 r2 fun v w =>
        writeVectorPair rt rt2 v w (vectorPairExit mode rn a2)) := fun l1 r1 l2 r2 a1 a2 => by
    unfold pairUnknown writeVectorPair
    split
    · exact pp_choose 6 (.bits size.transfer.bits) trivial (undef_det_bits size.transfer.bits) fun _ =>
        pp_choose 6 (.bits size.transfer.bits) trivial (undef_det_bits size.transfer.bits) fun _ =>
          pp_writeV_thenProg rt _ _ (pp_writeV_thenProg rt2 _ _ (pp_vectorPairExit mode rn a1 a2))
    · exact pp_writeV_thenProg rt _ _ (pp_writeV_thenProg rt2 _ _ (pp_vectorPairExit mode rn a1 a2))
  exact pp_call_mem_read _ _ size.transfer.bytes acc hel hrel
    (fun l => pr_call_mem_read _ _ acc hel hrel fun r => pr_tail l r (a1 + offset))
    (fun l => pr_call_mem_read _ _ acc hel hrel fun r => pr_tail l r (a2 + offset))
    (fun _ l1 l2 => pp_call_mem_read _ _ size.transfer.bytes acc hel hrel
      (fun r => pr_tail l1 r (a1 + offset)) (fun r => pr_tail l2 r (a2 + offset))
      (fun _ r1 r2 => pp_tail l1 r1 l2 r2 (a1 + offset) (a2 + offset)))

theorem strVectorPairProg_pair (mode : VectorPairAddressing) (size : VectorPairSize)
    (rn : BitVec 5) (rt rt2 : Fin 32) (offset : BitVec 64) :
    ProgPairV2 (strVectorPairProg mode size rn rt rt2 offset)
      (strVectorPairProg mode size rn rt rt2 offset) := by
  unfold strVectorPairProg
  refine pp_pairPrefix mode .MemOp_STORE rn fun acc hel hrel a1 a2 => ?_
  unfold storeVectorPair
  exact pp_peek_any _ _ fun v1a v1b => pp_peek_any _ _ fun v2a v2b =>
    pp_call_mem_write _ _ size.transfer.bytes acc v1a v1b hel hrel
      (fun _ => pr_call_mem_write _ _ acc v2a hel hrel (fun _ => pr_vectorPairExit mode rn (a1 + offset)))
      (fun _ => pr_call_mem_write _ _ acc v2b hel hrel (fun _ => pr_vectorPairExit mode rn (a2 + offset)))
      (fun _ => pp_call_mem_write _ _ size.transfer.bytes acc v2a v2b hel hrel
        (fun _ => pr_vectorPairExit mode rn (a1 + offset))
        (fun _ => pr_vectorPairExit mode rn (a2 + offset))
        (fun _ => pp_vectorPairExit mode rn (a1 + offset) (a2 + offset)))

private theorem pr_postProg (rn rm : BitVec 5) (base stride : BitVec 64) :
    ProgReach (postProg rn rm base stride) := by
  unfold postProg writeBaseProg; split
  · split
    · exact pr_setSP _ pr_done
    · exact pr_setX rn _ pr_done
  · exact pr_peek _ fun _ => by split; exact pr_setSP _ pr_done; exact pr_setX rn _ pr_done

private theorem pp_postProg (rn rm : BitVec 5) (b1 b2 s1 s2 : BitVec 64) :
    ProgPairV2 (postProg rn rm b1 s1) (postProg rn rm b2 s2) := by
  unfold postProg writeBaseProg; split
  · split
    · exact pp_setSP _ _ pp_done
    · exact pp_setX rn _ _ pp_done
  · exact pp_peek_any _ _ fun _ _ => by split; exact pp_setSP _ _ pp_done; exact pp_setX rn _ _ pp_done

private theorem pr_speSIMDFPTail_thenProg {k : Prog} (hk : ProgReach k) :
    ProgReach (speSIMDFPTail.thenProg k) := by
  unfold speSIMDFPTail Prog.thenProg
  exact pr_test_false_of_entry _ (fun s h => h.release.ctrl.speNotInFlight) hk

private theorem pp_speSIMDFPTail_thenProg {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (speSIMDFPTail.thenProg k1) (speSIMDFPTail.thenProg k2) := by
  unfold speSIMDFPTail Prog.thenProg
  exact pp_test_false_of_entry (fun s h => h.release.ctrl.speNotInFlight)
    (fun _ _ h => uc_speInFlight_eq h) hk

theorem pr_structureExitProg (rn : BitVec 5) (wb : Option (BitVec 5)) (base stride : BitVec 64) :
    ProgReach (structureExitProg rn wb base stride) := by
  unfold structureExitProg; cases wb with
  | none => exact pr_speSIMDFPTail
  | some rm => exact pr_speSIMDFPTail_thenProg (pr_postProg rn rm base stride)

theorem pp_structureExitProg (rn : BitVec 5) (wb : Option (BitVec 5)) (b1 b2 s1 s2 : BitVec 64) :
    ProgPairV2 (structureExitProg rn wb b1 s1) (structureExitProg rn wb b2 s2) := by
  unfold structureExitProg; cases wb with
  | none => exact pp_speSIMDFPTail
  | some rm => exact pp_speSIMDFPTail_thenProg (pp_postProg rn rm b1 b2 s1 s2)

theorem pr_loadStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k : Prog} (hk : ProgReach k) :
    ProgReach (loadStructureLane sz e rt addr acc k) := by
  unfold loadStructureLane
  exact pr_peek _ fun _ => pr_call_mem_read addr sz.lane.bytes acc hel hrel fun _ =>
    pr_writeV_thenProg rt _ hk

theorem pp_loadStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (a1 a2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k1 k2 : Prog} (hr1 : ProgReach k1) (hr2 : ProgReach k2) (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (loadStructureLane sz e rt a1 acc k1) (loadStructureLane sz e rt a2 acc k2) := by
  unfold loadStructureLane
  exact pp_peek_any _ _ fun _ _ => pp_call_mem_read a1 a2 sz.lane.bytes acc hel hrel
    (fun _ => pr_writeV_thenProg rt _ hr1) (fun _ => pr_writeV_thenProg rt _ hr2)
    (fun _ _ _ => pp_writeV_thenProg rt _ _ hk)

theorem pr_storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k : Prog} (hk : ProgReach k) :
    ProgReach (storeStructureLane sz e rt addr acc k) := by
  unfold storeStructureLane
  exact pr_peek _ fun _ => pr_call_mem_write addr sz.lane.bytes acc _ hel hrel (fun _ => hk)

theorem pp_storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (a1 a2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    {k1 k2 : Prog} (hr1 : ProgReach k1) (hr2 : ProgReach k2) (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (storeStructureLane sz e rt a1 acc k1) (storeStructureLane sz e rt a2 acc k2) := by
  unfold storeStructureLane
  exact pp_peek_any _ _ fun _ _ => pp_call_mem_write a1 a2 sz.lane.bytes acc _ _ hel hrel
    (fun _ => hr1) (fun _ => hr2) (fun _ => hk)

private theorem pp_rangeTransfer {α : Type} (count : Nat)
    (step1 step2 : Nat → α → (α → Prog) → Prog)
    (accum1 accum2 : α) (next1 next2 : α → Prog)
    (hstep : ∀ i a1 a2 k1 k2,
      (∀ v, ProgReach (k1 v)) → (∀ v, ProgReach (k2 v)) →
      (∀ v1 v2, ProgPairV2 (k1 v1) (k2 v2)) →
      ProgPairV2 (step1 i a1 k1) (step2 i a2 k2))
    (hr1 : ∀ i a k, (∀ v, ProgReach (k v)) → ProgReach (step1 i a k))
    (hr2 : ∀ i a k, (∀ v, ProgReach (k v)) → ProgReach (step2 i a k))
    (hnr1 : ∀ a, ProgReach (next1 a)) (hnr2 : ∀ a, ProgReach (next2 a))
    (hnext : ∀ a1 a2, ProgPairV2 (next1 a1) (next2 a2)) :
    ProgPairV2 (RangeTransfer.program count step1 accum1 next1)
      (RangeTransfer.program count step2 accum2 next2) := by
  have reach1 (n start : Nat) (a : α) : ProgReach (RangeTransfer.programFrom start n step1 a next1) := by
    induction n generalizing start a with
    | zero => exact hnr1 a
    | succ m ih => exact hr1 start a _ (ih (start + 1))
  have reach2 (n start : Nat) (a : α) : ProgReach (RangeTransfer.programFrom start n step2 a next2) := by
    induction n generalizing start a with
    | zero => exact hnr2 a
    | succ m ih => exact hr2 start a _ (ih (start + 1))
  have pair (n start : Nat) (a1 a2 : α) :
      ProgPairV2 (RangeTransfer.programFrom start n step1 a1 next1)
        (RangeTransfer.programFrom start n step2 a2 next2) := by
    induction n generalizing start a1 a2 with
    | zero => exact hnext a1 a2
    | succ m ih => exact hstep start a1 a2 _ _ (reach1 m (start + 1)) (reach2 m (start + 1)) (ih (start + 1))
  exact pair count 0 accum1 accum2

private theorem pr_structureRegisters (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    (count e : Nat) (cursor : BitVec 64 × Fin 32) {k : BitVec 64 × Fin 32 → Prog}
    (hk : ∀ c, ProgReach (k c)) :
    ProgReach (structureRegisters sz load base acc count e cursor k) := by
  unfold structureRegisters
  refine RangeTransfer.program_property ProgReach count _ cursor k ?_ hk
  intro _ c rest hrest
  cases load
  · exact pr_storeStructureLane sz e c.2 (base + c.1) acc hel hrel (hrest _)
  · exact pr_loadStructureLane sz e c.2 (base + c.1) acc hel hrel (hrest _)

private theorem pp_structureRegisters (sz : StructureSize) (load : Bool) (b1 b2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    (count e : Nat) (c1 c2 : BitVec 64 × Fin 32) (hreg : c1.2 = c2.2)
    {k1 k2 : BitVec 64 × Fin 32 → Prog}
    (hr1 : ∀ c, ProgReach (k1 c)) (hr2 : ∀ c, ProgReach (k2 c))
    (hk : ∀ x1 x2, x1.2 = x2.2 → ProgPairV2 (k1 x1) (k2 x2)) :
    ProgPairV2 (structureRegisters sz load b1 acc count e c1 k1)
      (structureRegisters sz load b2 acc count e c2 k2) := by
  have reach1 (n start : Nat) (c : BitVec 64 × Fin 32) :
      ProgReach (RangeTransfer.programFrom start n
        (fun _ a rest => if load then loadStructureLane sz e a.2 (b1 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))
          else storeStructureLane sz e a.2 (b1 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))) c k1) := by
    induction n generalizing start c with
    | zero => exact hr1 c
    | succ m ih =>
      cases load
      · exact pr_storeStructureLane sz e c.2 (b1 + c.1) acc hel hrel (ih (start + 1) _)
      · exact pr_loadStructureLane sz e c.2 (b1 + c.1) acc hel hrel (ih (start + 1) _)
  have reach2 (n start : Nat) (c : BitVec 64 × Fin 32) :
      ProgReach (RangeTransfer.programFrom start n
        (fun _ a rest => if load then loadStructureLane sz e a.2 (b2 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))
          else storeStructureLane sz e a.2 (b2 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))) c k2) := by
    induction n generalizing start c with
    | zero => exact hr2 c
    | succ m ih =>
      cases load
      · exact pr_storeStructureLane sz e c.2 (b2 + c.1) acc hel hrel (ih (start + 1) _)
      · exact pr_loadStructureLane sz e c.2 (b2 + c.1) acc hel hrel (ih (start + 1) _)
  have pair (n start : Nat) (x1 x2 : BitVec 64 × Fin 32) (heq : x1.2 = x2.2) :
      ProgPairV2
        (RangeTransfer.programFrom start n
          (fun _ a rest => if load then loadStructureLane sz e a.2 (b1 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))
            else storeStructureLane sz e a.2 (b1 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))) x1 k1)
        (RangeTransfer.programFrom start n
          (fun _ a rest => if load then loadStructureLane sz e a.2 (b2 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))
            else storeStructureLane sz e a.2 (b2 + a.1) acc (rest (a.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister a.2 1))) x2 k2) := by
    induction n generalizing start x1 x2 with
    | zero => exact hk x1 x2 heq
    | succ m ih =>
      rcases x1 with ⟨off1, r1⟩; rcases x2 with ⟨off2, r2⟩
      dsimp only at heq; subst heq
      cases load
      · exact pp_storeStructureLane sz e r1 (b1 + off1) (b2 + off2) acc hel hrel
          (reach1 m (start + 1) _) (reach2 m (start + 1) _) (ih (start + 1) _ _ rfl)
      · exact pp_loadStructureLane sz e r1 (b1 + off1) (b2 + off2) acc hel hrel
          (reach1 m (start + 1) _) (reach2 m (start + 1) _) (ih (start + 1) _ _ rfl)
  exact pair count 0 c1 c2 hreg

private theorem pr_structureElements (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    (registers : Nat) (rt : Fin 32) (offset : BitVec 64) {k : BitVec 64 → Prog}
    (hk : ∀ a, ProgReach (k a)) :
    ProgReach (structureElements sz load base acc registers rt offset k) := by
  unfold structureElements
  exact RangeTransfer.program_property ProgReach sz.elements _ offset k
    (fun e a rest hrest => pr_structureRegisters sz load base acc hel hrel registers e (a, rt)
      fun c => hrest c.1) hk

private theorem pp_structureElements (sz : StructureSize) (load : Bool) (b1 b2 : BitVec 64)
    (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    (registers : Nat) (rt : Fin 32) (o1 o2 : BitVec 64) {k1 k2 : BitVec 64 → Prog}
    (hr1 : ∀ a, ProgReach (k1 a)) (hr2 : ∀ a, ProgReach (k2 a))
    (hk : ∀ a1 a2, ProgPairV2 (k1 a1) (k2 a2)) :
    ProgPairV2 (structureElements sz load b1 acc registers rt o1 k1)
      (structureElements sz load b2 acc registers rt o2 k2) := by
  unfold structureElements
  exact pp_rangeTransfer sz.elements _ _ o1 o2 k1 k2
    (fun e a1 a2 r1 r2 hrr1 hrr2 hpp =>
      pp_structureRegisters sz load b1 b2 acc hel hrel registers e (a1, rt) (a2, rt) rfl
        (fun c => hrr1 c.1) (fun c => hrr2 c.1) (fun x1 x2 _ => hpp x1.1 x2.1))
    (fun e a rest hrest => pr_structureRegisters sz load b1 acc hel hrel registers e (a, rt) fun c => hrest c.1)
    (fun e a rest hrest => pr_structureRegisters sz load b2 acc hel hrel registers e (a, rt) fun c => hrest c.1)
    hr1 hr2 hk

theorem pp_structureTransfers (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (b1 b2 : BitVec 64) (acc : AccessDescriptor) (hel : acc.el = EL0) (hrel : isReleaseAccType acc)
    (rt : Fin 32) (o1 o2 : BitVec 64) {k1 k2 : BitVec 64 → Prog}
    (hr1 : ∀ a, ProgReach (k1 a)) (hr2 : ∀ a, ProgReach (k2 a))
    (hk : ∀ a1 a2, ProgPairV2 (k1 a1) (k2 a2)) :
    ProgPairV2 (structureTransfers sz shape load b1 acc rt o1 k1)
      (structureTransfers sz shape load b2 acc rt o2 k2) := by
  unfold structureTransfers
  exact pp_rangeTransfer shape.repeats _ _ o1 o2 k1 k2
    (fun r a1 a2 r1 r2 hrr1 hrr2 hpp =>
      pp_structureElements sz load b1 b2 acc hel hrel shape.registers (rotateRegister rt r) a1 a2 hrr1 hrr2 hpp)
    (fun r a rest hrest => pr_structureElements sz load b1 acc hel hrel shape.registers (rotateRegister rt r) a hrest)
    (fun r a rest hrest => pr_structureElements sz load b2 acc hel hrel shape.registers (rotateRegister rt r) a hrest)
    hr1 hr2 hk

theorem structureProg_pair (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) :
    ProgPairV2 (structureProg sz shape load rn rt) (structureProg sz shape load rn rt) := by
  unfold structureProg
  exact pp_checkAdvSimd (pp_bumps [4362, 4363, 4364]
    (pp_accASIMDProg (structureOp load) false _ fun acc hel hrel =>
      pp_baseProg rn fun b1 b2 =>
        pp_structureTransfers sz shape load b1 b2 acc hel hrel rt 0#64 0#64
          (fun _ => pr_speSIMDFPTail) (fun _ => pr_speSIMDFPTail) (fun _ _ => pp_speSIMDFPTail)))

theorem structurePostProg_pair (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) :
    ProgPairV2 (structurePostProg sz shape rn rm rt) (structurePostProg sz shape rn rm rt) := by
  unfold structurePostProg structureBaseProg
  exact pp_checkAdvSimd (pp_bumps [4362, 4363, 4364]
    (pp_accASIMDProg (structureOp true) false true fun acc hel hrel =>
      pp_baseProg rn fun b1 b2 =>
        pp_structureTransfers sz shape true b1 b2 acc hel hrel rt 0#64 0#64
          (fun s => pr_structureExitProg rn (some rm) b1 s)
          (fun s => pr_structureExitProg rn (some rm) b2 s)
          (fun s1 s2 => pp_structureExitProg rn (some rm) b1 b2 s1 s2)))

theorem singleStructureProg_pair (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    ProgPairV2 (singleStructureProg load format rn post rt)
      (singleStructureProg load format rn post rt) := by
  unfold singleStructureProg structureBaseProg
  refine pp_checkAdvSimd (pp_bumps [4335, 4336, 4337]
    (pp_accASIMDProg (structureOp load) false _ fun acc hel hrel =>
      pp_baseProg rn fun b1 b2 => ?_))
  unfold transferProg
  cases format with
  | lane width index =>
    cases load
    · exact pp_storeStructureLane ⟨true, width⟩ index.val rt b1 b2 acc hel hrel
        (pr_structureExitProg rn post b1 _) (pr_structureExitProg rn post b2 _)
        (pp_structureExitProg rn post b1 b2 _ _)
    · exact pp_loadStructureLane ⟨true, width⟩ index.val rt b1 b2 acc hel hrel
        (pr_structureExitProg rn post b1 _) (pr_structureExitProg rn post b2 _)
        (pp_structureExitProg rn post b1 b2 _ _)
  | replicate sz =>
    unfold replicateProg
    exact pp_call_mem_read b1 b2 sz.lane.bytes acc hel hrel
      (fun _ => pr_writeV_thenProg rt _ (pr_structureExitProg rn post b1 _))
      (fun _ => pr_writeV_thenProg rt _ (pr_structureExitProg rn post b2 _))
      (fun _ _ _ => pp_writeV_thenProg rt _ _ (pp_structureExitProg rn post b1 b2 _ _))

end IsaWitness.Std.Leak.Rel2
end
