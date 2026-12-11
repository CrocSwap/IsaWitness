/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Proof.S6Exception
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

@[expose] public section

/-!
# Pilot C3: Pending Physical IRQ (`TakePendingInterrupts = true`) Through `__TopLevel ()`

Proves end-to-end through `__TopLevel ()` that when a physical IRQ is pending and unmasked at EL0
(with virtual interrupt routing disabled in `HCR_EL2` and `SCR_EL3.IRQ = 0`), `TakePendingInterrupts`
takes the physical IRQ exception to EL1 or EL2 (`off = 0x80`, `.irq`), `__TopLevel ()` catches
`Error_ExceptionTaken ()` and returns `.ok () t`, and `t` satisfies `ExceptionReceiptOutcome .irq`.

Includes `pilotC3_pendingIrq_entry_sat` (full hypothesis-set satisfiability witness, using
`Translate.runVal (__GIC_InterruptPending ()) s = some true` per boss `b370`) and
`pilotC3_pendingIrq_entry`. Zero new public definitions.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! ## Concrete Satisfiability Witness (Witness First) -/

private def witIrqFeats : Vector Bool 259 :=
  Vector.ofFn fun i : Fin 259 =>
    witFeats[i] || i.val == Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS)

private noncomputable def witRegsIrq : Regs :=
  let r0 : Regs := default
  let r1 : Regs :=
    { r0 with
      FeatureImpl := witIrqFeats
      PSTATE := { r0.PSTATE with EL := 0#2, nRW := 0#1, IL := 0#1, SS := 0#1, BTYPE := 0#2, I := 0#1 }
      _PC := 0x4000#64
      TSTATE := { r0.TSTATE with depth := 0 }
      __emulator_termination_opcode := none
      Branchtypetaken := BranchType.BranchType_UNKNOWN
      bank_BitVec_32 := witBank32
      bank_BitVec_64 := witBank64
      bank_Bool := witBankBool
      bank_Int := witBankInt
    }
  Register.__GIC_Pending.set (some (default : InterruptID)) r1

private noncomputable def witStateIrq : State :=
  { (default : State) with regs := witRegsIrq }

private theorem witRegsIrq_feat_ne (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (hne : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS)) :
    featureAt witRegsIrq f = featureAt witRegs f := by
  change witIrqFeats[Sail.Int.toNatChecked (num_of_Feature f)]! =
    witFeats[Sail.Int.toNatChecked (num_of_Feature f)]!
  rw [getElem!_pos witIrqFeats _ hf, getElem!_pos witFeats _ hf]
  simp [witIrqFeats, Vector.getElem_ofFn, hne]

private theorem witRegsIrq_feat_ras : featureAt witRegsIrq .FEAT_RAS = true := by
  have hf : Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS) < 259 := by decide
  change witIrqFeats[Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS)]! = true
  rw [getElem!_pos witIrqFeats _ hf]
  simp only [witIrqFeats, Vector.getElem_ofFn, beq_self_eq_true, Bool.or_true]

private theorem witRegsIrq_feat_false (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h0 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0))
    (h1 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL1))
    (h3 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))
    (hr : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS))
    (hl : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2))
    (he : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_E0PD) := by decide) :
    featureAt witRegsIrq f = false := by
  rw [witRegsIrq_feat_ne f hf hr]
  exact witRegs_feat_false f hf h0 h1 h3 hl hr he

private theorem witRegsIrq_feat_aa64el0 : featureAt witRegsIrq .FEAT_AA64EL0 = true := by
  rw [witRegsIrq_feat_ne .FEAT_AA64EL0 (by decide) (by decide)]; exact witRegs_feat_aa64el0

private theorem witRegsIrq_feat_aa64el1 : featureAt witRegsIrq .FEAT_AA64EL1 = true := by
  rw [witRegsIrq_feat_ne .FEAT_AA64EL1 (by decide) (by decide)]; exact witRegs_feat_aa64el1

private theorem witRegsIrq_feat_aa64el3 : featureAt witRegsIrq .FEAT_AA64EL3 = true := by
  rw [witRegsIrq_feat_ne .FEAT_AA64EL3 (by decide) (by decide)]; exact witRegs_feat_aa64el3

private theorem witRegsIrq_haveEL3 : haveEL witRegsIrq EL3 = true := by
  unfold haveEL
  simp [EL3, EL0, EL1, EL2, witRegsIrq_feat_aa64el3]

private theorem witRegsIrq_census : CensusReady witRegsIrq := by
  have hDbg89 : featureAt witRegsIrq .FEAT_Debugv8p9 = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA32_1 : featureAt witRegsIrq .FEAT_AA32EL1 = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE2 : featureAt witRegsIrq .FEAT_MTE2 = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBRBE : featureAt witRegsIrq .FEAT_BRBE = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRME : featureAt witRegsIrq .FEAT_RME = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD128 : featureAt witRegsIrq .FEAT_D128 = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE4 : featureAt witRegsIrq .FEAT_MTE4 = false := witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlim : debugCountLimit witRegsIrq = 16 := by simp [debugCountLimit, hDbg89, hA32_1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Or.inr ⟨by decide +kernel, by rw [hlim]; decide +kernel⟩,
            Or.inr ⟨by decide +kernel, by rw [hlim]; decide +kernel⟩,
            Or.inr ⟨by decide +kernel, by decide +kernel⟩⟩
  · decide +kernel
  · decide +kernel
  · refine ⟨by decide +kernel, fun h => by rw [hMTE2] at h; cases h⟩
  · intro h; rw [hBRBE] at h; cases h
  · intro h; rw [hRME] at h; cases h
  · refine ⟨⟨(fun h => by rw [hD128] at h; cases h), (fun h => by rw [hMTE4] at h; cases h)⟩, ?_,
            (fun h => by rw [hRME] at h; cases h), (fun h => by rw [hRME] at h; cases h)⟩
    intro i hi
    have hm1 : Register.MAIR_EL1.get witRegsIrq = 0xFF#64 := by decide +kernel
    have hm2 : Register.MAIR_EL2.get witRegsIrq = 0#64 := by decide +kernel
    have hm3 : Register.MAIR_EL3.get witRegsIrq = 0#64 := by decide +kernel
    rw [hm1, hm2, hm3]
    have hok0 : MairByteOk witRegsIrq 0#8 := by unfold MairByteOk; decide +kernel
    have hokFF : MairByteOk witRegsIrq 0xFF#8 := by unfold MairByteOk; decide +kernel
    have h0 : ∀ j < 8, mairByte 0#64 j = 0#8 := by
      intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    have hFF : mairByte 0xFF#64 i = if i = 0 then 0xFF#8 else 0#8 := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [h0 i hi, hFF]
    split <;> exact ⟨‹_›, hok0, hok0⟩

private theorem witRegsIrq_kernelCfg : KernelMaintainedCfg witRegsIrq := by
  refine ⟨?_, Or.inr (by decide +kernel), witRegsIrq_census.encoding.mairEncodings, by unfold EL0E0pd1 EL0E0pd1Of; decide +kernel⟩
  intro a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem witRegsIrq_implParams : ImplementationParametersWellFormed witRegsIrq := by
  have hfa : featureAt witRegsIrq .FEAT_SME_FA64 = false :=
    witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, ValidImplementedVectorLength, hfa]
  decide +kernel

private theorem witRegsIrq_secEnc : SecurityEncodingValid witRegsIrq := by
  have hRME : featureAt witRegsIrq .FEAT_RME = false :=
    witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [SecurityEncodingValid, hRME]

private theorem witStateIrq_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateIrq false := by
  intro t same
  have hr : t.regs = witRegsIrq := same.1
  have hSPE : featureAt t.regs .FEAT_SPE = false := by
    rw [hr]; exact witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let start := bumpState 591 (bumpState 590 t)
  have hHsp : HaveStatisticalProfiling () start = .ok false start := by
    unfold HaveStatisticalProfiling
    simp [start, bumpState, hSPE]
  obtain ⟨v, hd⟩ := drawSecurity_ok (nextLabel 591 (bumpState 590 t)) start
  refine ⟨start, ?_, rfl, rfl, rfl, rfl⟩
  unfold StatisticalProfilingEnabled StatisticalProfilingEnabled__1
  simp only [bind, EStateM.bind, occLabel_run, PreSail.readReg_apply,
    PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, sail_ite_apply]
  simp only [start, bumpState] at hd hHsp ⊢
  simp only [hd, hHsp]
  rfl

private theorem witStateIrq_debugOff : Debug.Off witStateIrq where
  mdscr := ⟨by decide +kernel, by decide +kernel⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateIrq
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateIrq.regs) 0 32 = 0#32 by decide +kernel] at h
    edecr := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ }
  speOff := witStateIrq_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegsIrq_haveEL3
    (by decide +kernel)

private theorem witStateIrq_userReadyCycle : UserReadyCycle witStateIrq where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsIrq_feat_aa64el0
  noAArch32Above := ⟨witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegsIrq_implParams
  securityEncoding := witRegsIrq_secEnc
  census := witRegsIrq_census
  seeClean := by decide +kernel
  noTx := Or.inr rfl
  cfg := {
    software := witRegsIrq_kernelCfg
    debugOff := witStateIrq_debugOff
    catchQuiet := by unfold Exception.CatchQuiet; decide +kernel
    cycleReady := ⟨rfl, rfl⟩
  }

private theorem witRegsIrq_intCfg : CycleInterruptEntryConfig witRegsIrq :=
  ⟨Exception.EntryLivenessConfig.intro
     witRegsIrq_feat_aa64el0
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     ⟨witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     witRegsIrq_implParams,
   witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsIrq_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsIrq_feat_ras⟩

/-- Satisfiability witness for the full hypothesis set of `pilotC3_pendingIrq_entry`. -/
theorem pilotC3_pendingIrq_entry_sat :
    ∃ s : State,
      UserReadyCycle s ∧
      CycleInterruptEntryConfig s.regs ∧
      s.regs.PSTATE.I = 0#1 ∧
      _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 ∧
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
      _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
      _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
      Translate.runVal (__GIC_InterruptPending ()) s = some true := by
  refine ⟨witStateIrq, witStateIrq_userReadyCycle, witRegsIrq_intCfg, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  unfold Translate.runVal __GIC_InterruptPending
  rfl

/-! ## Pilot C3 Theorem: Pending Physical IRQ Through `__TopLevel ()` -/

private theorem pendPhys_irq_true (s : State) (mask : BitVec 3)
    (el0 : s.regs.PSTATE.EL = EL0)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (hMaskI : mask.getLsbD 1 = false)
    (hGic : (Register.__GIC_Pending.get s.regs).isSome = true) :
    ∃ (out : State),
      AArch64_PendingUnmaskedPhysicalInterrupts mask s = .ok (false, true, false) out ∧
      Same s out := by
  have hPendGic : ∀ u : State, u.regs = s.regs → __GIC_InterruptPending () u = .ok true u := by
    intro u hu
    unfold __GIC_InterruptPending
    simp only [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]
    change EStateM.Result.ok (is_some (Register.__GIC_Pending.get u.regs)) u = .ok true u
    rw [hu]
    cases hg : Register.__GIC_Pending.get s.regs
    · rw [hg] at hGic; cases hGic
    · rfl
  let s0 := bumpState 710 (bumpState 709 (bumpState 708 (bumpState 707 s)))
  have hs0 : s0.regs = s.regs := rfl
  let s1 := bumpState 711 s0
  have hs1 : s1.regs = s.regs := rfl
  have hGic0 : __GIC_InterruptPending () s0 = .ok true s0 := hPendGic s0 hs0
  have hNmi1 : featureAt s1.regs .FEAT_NMI = false := by rw [hs1]; exact noNmi
  have hBitAnd : ∀ (m ov : BitVec 3), m.getLsbD 1 = false → (m &&& ~~~ov).getLsbD 1 = false := by
    intro m ov hm; simp only [BitVec.getLsbD_and, hm, Bool.false_and]
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get, pure, EStateM.pure,
    IsPhysicalSErrorPending, Bool.false_eq_true, ↓reduceIte,
    IRQPending, FIQPending, HaveFeatNMI, feature_run]
  rw [show __GIC_InterruptPending () (bumpState 710 (bumpState 709 (bumpState 708 (bumpState 707 s)))) =
    .ok true s0 from hGic0]
  simp only
  rw [show featureAt s1.regs .FEAT_NMI = false from hNmi1]
  simp only [EStateM.pure, Bool.false_eq_true, ↓reduceIte]
  have hel2 : EL2Enabled () s1 = .ok (el2Enabled s1).1 (el2Enabled s1).2 := el2Enabled_run s1
  have hel2Regs : (el2Enabled s1).2.regs = s.regs := (el2Enabled_regs s1).trans hs1
  rw [hel2]
  have hFinal : ∀ (m3 : BitVec 3), m3.getLsbD 1 = false →
      (((0#1 +++ 1#1) +++ 0#1) &&& ~~~m3) = 0b010#3 := by
    intro m3 hm3
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rcases k with _ | k
    · simp (config := {decide := true})
    · rcases k with _ | k
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hm3, Bool.not_false, Bool.and_true]
        decide
      · rcases k with _ | k
        · simp (config := {decide := true})
        · omega
  have hTri : ∀ (m3 : BitVec 3), m3.getLsbD 1 = false →
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((if false = true then 1#1 else 0#1) +++ if true = true then 1#1 else 0#1) +++ if false = true then 1#1 else 0#1) &&& ~~~m3) 2]) == 1#1,
       BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((if false = true then 1#1 else 0#1) +++ if true = true then 1#1 else 0#1) +++ if false = true then 1#1 else 0#1) &&& ~~~m3) 1]) == 1#1,
       BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((if false = true then 1#1 else 0#1) +++ if true = true then 1#1 else 0#1) +++ if false = true then 1#1 else 0#1) &&& ~~~m3) 0]) == 1#1) =
      (false, true, false) := by
    intro m3 hm3
    change (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((0#1 +++ 1#1) +++ 0#1) &&& ~~~m3)) 2]) == 1#1,
            BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((0#1 +++ 1#1) +++ 0#1) &&& ~~~m3)) 1]) == 1#1,
            BitVec.setWidth 1 (BitVec.join1 [BitVec.access ((((0#1 +++ 1#1) +++ 0#1) &&& ~~~m3)) 0]) == 1#1) = _
    rw [hFinal m3 hm3]
    decide
  have hSame1 : Same s (el2Enabled s1).2 :=
    ⟨hel2Regs, (el2Frame s1).2.1, (el2Frame s1).2.2.1, (el2Frame s1).2.2.2⟩
  have hPstGet : ∀ r : Regs, Register.PSTATE.get r = r.PSTATE := fun _ => rfl
  have hEl0_1 : (el2Enabled s1).2.regs.PSTATE.EL = EL0 := by rw [hel2Regs]; exact el0
  have hNe3_1 : (EL0 != EL3) = true := rfl
  have hNe0_1 : (EL0 != EL0) = false := rfl
  have hEq0_1 : (EL0 == EL0) = true := rfl
  cases he2 : (el2Enabled s1).1
  · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, Regime.haveEL_run EL3]
    cases haveEL (el2Enabled s1).2.regs EL3
    · simp only [Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply, EStateM.pure,
        hPstGet, hEl0_1, hNe0_1, Bool.false_and]
      exact ⟨(el2Enabled s1).2, congrArg (EStateM.Result.ok · _) (hTri mask hMaskI), hSame1⟩
    · simp only [↓reduceIte, EStateM.bind, PreSail.readReg_apply, hPstGet,
        hEl0_1, hNe3_1, hNe0_1, Bool.false_and, Bool.false_eq_true, EStateM.pure]
      exact ⟨(el2Enabled s1).2, congrArg (EStateM.Result.ok · _) (hTri _ (hBitAnd mask _ hMaskI)), hSame1⟩
  · have hSame2 : Same s (bumpState 712 (el2Enabled s1).2) := hSame1
    have hEl0_2 : (bumpState 712 (el2Enabled s1).2).regs.PSTATE.EL = EL0 := hEl0_1
    simp only [↓reduceIte, EStateM.bind, occLabel_run, EStateM.get, HaveVirtHostExt, feature_run,
      PreSail.readReg_apply, EStateM.pure]
    cases featureAt (bumpState 712 (el2Enabled s1).2).regs .FEAT_VHE <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply, EStateM.pure]) <;>
      cases (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get (bumpState 712 (el2Enabled s1).2).regs) == 1#1) <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply, EStateM.pure]) <;>
      cases htge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (bumpState 712 (el2Enabled s1).2).regs) == 1#1) <;>
      (simp only [htge, Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply,
          hPstGet, hEl0_2, hEq0_1, EStateM.pure, Regime.haveEL_run EL3]
       cases haveEL (bumpState 712 (el2Enabled s1).2).regs EL3
       · simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure, hEl0_2, hNe0_1, Bool.false_and]
         exact ⟨bumpState 712 (el2Enabled s1).2, congrArg (EStateM.Result.ok · _) (hTri _ (hBitAnd mask _ hMaskI)), hSame2⟩
       · simp only [↓reduceIte, EStateM.bind, PreSail.readReg_apply, hPstGet,
           hEl0_2, hNe3_1, hNe0_1, Bool.false_and, Bool.false_eq_true, EStateM.pure]
         exact ⟨bumpState 712 (el2Enabled s1).2, congrArg (EStateM.Result.ok · _) (hTri _ (hBitAnd _ _ (hBitAnd mask _ hMaskI))), hSame2⟩)

private theorem physicalIRQCut_el12 (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false)
    (noEl3Irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      Same s entry ∧ InterruptTarget entry el ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_IRQ ∧
      rec.pavalid = false ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalIRQRoute next () s = next el rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  have hExcPa : ∃ r : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_IRQ) u r ∧
      r.exceptype = .Exception_IRQ ∧ r.pavalid = false :=
    ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, hPa⟩ := hExcPa
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to2 then EL2 else EL1
  have h12 : target = 1#2 ∨ target = 2#2 := by
    unfold target; cases to2
    · exact Or.inl rfl
    · exact Or.inr rfl
  have route : InterruptTarget s target := by
    have ht := physicalTarget s false to2 (fun h => by cases h) (fun h => (Bool.and_eq_true_iff.mp h).1)
    simpa [target] using ht
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  refine ⟨entry, target, rec, se, dest, h12, hKind, hPa, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := Regime.haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have noR3 : (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1) = false := by
    rw [noEl3Irq]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    simp only [physicalIRQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, noR3, rP, rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
      assertOk] <;> rfl

/-- **Pilot C3 (pending physical IRQ through `__TopLevel ()`).**
Single-state hypotheses ONLY (non-vacuous via `pilotC3_pendingIrq_entry_sat`).
When an unmasked physical IRQ is pending at EL0 (`PSTATE.I = 0`, `Translate.runVal (__GIC_InterruptPending ()) s = some true`,
virtual interrupt routing disabled in `HCR_EL2`, `SCR_EL3.IRQ = 0`), `__TopLevel ()` takes the physical IRQ
exception to EL1 or EL2 (`off = 0x80`, `.irq`) without executing any instruction. -/
theorem pilotC3_pendingIrq_entry
    (real : Type) [SailReal real] [SailReal.Laws real]
    (s : State)
    (hready : UserReadyCycle s)
    (hintCfg : CycleInterruptEntryConfig s.regs)
    (hUnmasked : s.regs.PSTATE.I = 0#1)
    (hNoEl3Irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (hNoAmo : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1)
    (hNoImo : _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1)
    (hNoFmo : _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1)
    (hGicPend : Translate.runVal (__GIC_InterruptPending ()) s = some true) :
    (∀ err t, (__TopLevel (real := real) () : SailM Unit) s ≠ .error err t) ∧
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .irq ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0x80 evState t ∧
      ExceptionReceiptOutcome .irq evState t := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  have hGicIsSome : (Register.__GIC_Pending.get s.regs).isSome = true := by
    unfold Translate.runVal __GIC_InterruptPending at hGicPend
    simp only [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure] at hGicPend
    cases hg : s.regs.bank_Option_InterruptID .__GIC_Pending <;>
      simp [hg, Register.__GIC_Pending, Regs.ref_Option_InterruptID, is_some] at hGicPend ⊢
  obtain ⟨entryCfg, noNmi, noTme, _⟩ := hintCfg
  have noRme : featureAt s.regs .FEAT_RME = false := entryCfg.2.2.2.2.1
  -- 1. Cycle draws: s → (req, s0) with req.take_IRQ = true and Same s s0
  have hDrawsEx : ∃ req s0, cycleDraws s = .ok req s0 ∧ req.take_IRQ = true ∧ Same s s0 := by
    unfold cycleDraws undefined_InterruptReq
    simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
      EStateM.get, get, getThe, MonadStateOf.get, halted_run, pure, EStateM.pure]
    exact ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨req, s0, hDraws, hReqIrq, hSame0⟩ := hDrawsEx
  -- 2. Evaluate TakePendingInterrupts req s0 → physicalIRQRoute at before
  have hMaskI0 : (s0.regs.PSTATE.A +++ (s0.regs.PSTATE.I +++ s0.regs.PSTATE.F)).getLsbD 1 = false := by
    rw [hSame0.1, hUnmasked]
    have h : ∀ a f : BitVec 1, (a +++ (0#1 +++ f)).getLsbD 1 = false := by decide
    exact h _ _
  have hPendCut : ∃ (before : State), Same s0 before ∧
      TakePendingInterrupts req s0 =
        (ordinaryInterruptCaller .Exception_IRQ false req.iesb_req >>= fun _ => pure true) before := by
    have hUser0 := userCtx_congr hUser hSame0.1
    have hA64 : ∀ t, Same s0 t → Keeps (UsingAArch32 ()) t false := fun t same =>
      ⟨t, usingAArch32_false t (same.1 ▸ hUser0.aarch64) (by rw [same.1, hUser0.aa64el0]; rfl),
        rfl, rfl, rfl, rfl⟩
    have hTme : ∀ t, Same s0 t → Keeps (HaveTME ()) t false := fun t same => by
      have q := isFeatureImplemented_query .FEAT_TME t
      rw [show featureAt t.regs .FEAT_TME = false from same.1 ▸ (hSame0.1 ▸ noTme)] at q
      exact ⟨t, q, rfl, rfl, rfl, rfl⟩
    have hVirt : ∀ t mask, Same s0 t → Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t (false, false, false) := by
      intro t mask same
      obtain ⟨v, out, hrun, frame, se, irq, fiq⟩ :=
        virtualSurveyGuards t mask (same.1 ▸ hUser0.el0) (same.1 ▸ hUser0.noAArch32Above.2.2)
          (same.1 ▸ (hSame0.1 ▸ noNmi))
      have hv1 : v.1 = false := by
        cases h : v.1
        · rfl
        · have hg := (se h).2.2; rw [same.1, hSame0.1, hNoAmo] at hg; cases hg
      have hv2 : v.2.1 = false := by
        cases h : v.2.1
        · rfl
        · have hg := (irq h).2.2; rw [same.1, hSame0.1, hNoImo] at hg; cases hg
      have hv3 : v.2.2 = false := by
        cases h : v.2.2
        · rfl
        · have hg := (fiq h).2.2; rw [same.1, hSame0.1, hNoFmo] at hg; cases hg
      have hveq : v = (false, false, false) := Prod.ext hv1 (Prod.ext hv2 hv3)
      rw [hveq] at hrun
      exact ⟨out, hrun, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩
    have hPhys : ∀ t, Same s0 t →
        Keeps (AArch64_PendingUnmaskedPhysicalInterrupts (t.regs.PSTATE.A +++ (t.regs.PSTATE.I +++ t.regs.PSTATE.F))) t
          (false, true, false) := by
      intro t same
      obtain ⟨out, hrun, frame⟩ := pendPhys_irq_true t
        (t.regs.PSTATE.A +++ (t.regs.PSTATE.I +++ t.regs.PSTATE.F)) (same.1 ▸ hUser0.el0)
        (same.1 ▸ (hSame0.1 ▸ noNmi))
        (by rw [same.1]; exact hMaskI0) (by rw [same.1, hSame0.1]; exact hGicIsSome)
      exact ⟨out, hrun, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩
    suffices H : LeadFrom s0 (TakePendingInterrupts req) s0
        (fun x => x = (ordinaryInterruptCaller .Exception_IRQ false req.iesb_req >>= fun _ => pure true)) by
      obtain ⟨sel, before, hsel, hsb, heq⟩ := H (same_refl' s0)
      subst hsel
      exact ⟨before, hsb, heq⟩
    unfold TakePendingInterrupts
    repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
    refine leadFrom_bindv (fun e => hA64 _ e) fun _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
    refine leadFrom_bindv (fun e => hVirt _ _ e) fun _ => ?_
    refine leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine leadFrom_bindv (fun e => by
      have hp := hPhys _ e
      simpa only [e.1] using hp) fun _ => ?_
    simp only [hReqIrq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
      Bool.or_false, ite_self, pure_bind, bind_assoc]
    refine leadFrom_bindv (fun e => hTme _ e) fun _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact leadFrom_refl rfl
  obtain ⟨before, hSameB0, hTakeEq⟩ := hPendCut
  have hSameB : Same s before := same_trans' hSame0 hSameB0
  have hUserB := userCtx_congr hUser hSameB.1
  -- 3. Physical IRQ route: before → entry, target ∈ {EL1, EL2}, rec.exceptype = .Exception_IRQ
  obtain ⟨entry, el, rec, hSameEB, hTarget, hEl12, hRecKind, hPaL, hRoute⟩ :=
    physicalIRQCut_el12 before hUserB.el0 hUserB.noAArch32Above.2.2 (by rw [hSameB.1]; exact hNoEl3Irq)
  have hSameE : Same s entry := same_trans' hSameB hSameEB
  -- 4. TakeException liveness + Iesb.takeException_observed
  have hHaltedE : haltedAt entry.regs = false := hSameE.1 ▸ haltedAt_of_off hready.cfg.debugOff
  have hCtxE : Exception.Iesb.EntryCtx el entry :=
    exceptionEntry_ctx_of_available entry entry (same_refl' entry) (userCtx_congr hUser hSameE.1)
      hHaltedE (hSameE.1 ▸ noRme) (hSameE.1 ▸ noTme) el hTarget.1 hTarget.2.1 hTarget.2.2
  have hQuietE : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [hSameE.1]; exact hready.cfg.catchQuiet
  have hCfgE : Exception.EntryLivenessConfig entry.regs := hSameE.1 ▸ entryCfg
  have hKindL : Exception.EntryLivenessKind rec.exceptype := by
    rw [hRecKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hLenL : Exception.EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [hRecKind, entryReportReadsLength_iff]; simp
  obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec before.regs._PC 0x80 entry hCtxE hQuietE
    (by rw [hSameE.1]; exact hready.el0) hCfgE ⟨hKindL, hLenL, hPaL⟩
  have hObs := (Iesb.takeException_observed el rec before.regs._PC 0x80 entry hCtxE hQuietE).2
    (.Error_ExceptionTaken ()) t hTaken
  have hPcB : before.regs._PC = s.regs._PC := congrArg Regs._PC hSameB.1
  have hReceipt : Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0x80 entry t := by
    have hr := hObs.2; rwa [hPcB] at hr
  have hCls : ExceptionClass.ofException rec.exceptype = .irq := by rw [hRecKind]; rfl
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hReceipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  -- 5. Assemble __TopLevel () s = .ok () t
  have hTakeTaken : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t := by
    rw [hTakeEq]
    have hOrd : ordinaryInterruptCaller .Exception_IRQ false req.iesb_req before =
        AArch64_TakeException el rec before.regs._PC 0x80 entry := by
      exact hRoute AArch64_TakeException
    simp only [bind, EStateM.bind, hOrd, hTaken]
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    have hEq := topLevel_userBody (real := real) cycleSplit userStep s hready.cfg.debugOff
    rw [hEq]
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, hTakeTaken]
    rfl
  have hOut : ExceptionReceiptOutcome .irq entry t :=
    ⟨el, rec, s.regs._PC, 0x80, hEl12, hCls.symm, hElT, hReceipt⟩
  exact ⟨(fun err t' hErr => by rw [hTop] at hErr; cases hErr),
    ⟨t, entry, el, rec, hTop, congrArg Regs._PC hSameE.1, by rw [hSameE.1]; exact hready.el0,
      hEl12, hCls, hElT, hReceipt, hOut⟩⟩


end IsaWitness.Std.Cycle.Proof
