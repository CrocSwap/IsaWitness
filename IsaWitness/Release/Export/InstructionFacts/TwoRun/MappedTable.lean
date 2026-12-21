/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config
public import IsaWitness.Release.TwoRun.CycleBaseline
public import IsaWitness.Release.Export.UserSplitReady
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.UserDebugRegisters

/-!
# `Release.TwoRun.LoadWitness`: concrete GB10 EL20 inhabitant of `NoBti ∧ LoadTableInv` (D1712 WS9)

Closes WS4 MED-2 / O7 using the measured GB10 VHE (`Regime_EL20`) witness state
`IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start` (which has a real 4-level page table mapping
VA `0` to PA `0x20000` and `CycleExecReady` proved in `Release.Export.UserSplitReady.ready`) with
`userPrefix`'s `pipeReg.set ()` applied, proving:
* `el20State_edscr_fixed`: `EdscrFixed (pipeReg.set () start.regs)` (fixed point of `pipeReg`);
* `el20State_noBti_loadTableInv`: `NoBti ∧ LoadTableInv` at the witness state;
* `el20State_distinct_secret_pair`: unconditional concrete non-vacuity witness — `∃ s₁ s₂ : State,
  s₂.regs ≠ s₁.regs ∧ EdscrFixed s₁.regs ∧ NoBti s₁.regs ∧
  SLow ⟨aluLab pub (fun _ => True), LoadTableInv s₁.regs (fun _ => True)⟩ s₁ s₂`
  for any `pub` with `Loc.gpr ⟨0, by decide⟩ ∉ pub`.
-/

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.UserView IsaWitness.Std.Leak IsaWitness.Forms.TwoRun
open IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem regMap_set_self {K : Type} [DecidableEq K] {V : Type} (m : RegMap K V) (k : K) :
    m.set k (m k) = m := by
  funext x
  unfold RegMap.set
  split
  · subst_vars; rfl
  · rfl

private theorem withUserBits_self (x : BitVec 64) : withUserBits x x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [withUserBits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases userPstateMask.getLsbD i <;> rfl

/-- Single bundled kernel evaluation on `start.regs` for the concrete GB10 witness fields not
already projected by `UserSplitReady.ready`. -/
private theorem start_extra_facts :
    Register._EDSCR.get start.regs = 2#32 ∧
    Register.MDCCSR_EL0.get start.regs = 0#64 ∧
    ArmFull.Functions._get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get start.regs) = 0#1 ∧
    BitVec.slice (Register.OSECCR_EL1.get start.regs) 0 32 = 0#32 ∧
    featureAt start.regs .FEAT_BRBE = false ∧
    featureAt start.regs .FEAT_AA32EL0 = false ∧
    featureAt start.regs .FEAT_SME = false ∧
    featureAt start.regs .FEAT_PFAR = false ∧
    featureAt start.regs .FEAT_GCS = false ∧
    featureAt start.regs .FEAT_TME = false ∧
    featureAt start.regs .FEAT_NV2 = false ∧
    ValidImplementedVectorLength (maximumNonStreamingVectorLength start.regs) ∧
    (match start.regs.«__ThisInstrEnc» with | .__T16 => false | _ => true) = true ∧
    start.regs.PSTATE.BTYPE = 0#2 ∧
    Register.__tlb_enabled.get start.regs = false ∧
    IsaWitness.Std.Leak.WalkRegime.host0R start.regs = true ∧
    IsaWitness.Std.Leak.WalkRegime.elUsingR EL3 start.regs = false := by
  unfold maximumNonStreamingVectorLength ValidImplementedVectorLength
  decide +kernel

private theorem start_kmc_atoms :
    (∀ a ∈ kernelMaintainedCfgAtoms, a.holds start.regs = true) ∧
    (∀ i : Fin 8,
      MairByteOk start.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get start.regs) i.val) ∧
      MairByteOk start.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get start.regs) i.val) ∧
      MairByteOk start.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get start.regs) i.val)) ∧
    EL0E0pd1 start.regs := by
  unfold MairByteOk EL0E0pd1 EL0E0pd1Of
  decide +kernel

private theorem el20_edscr :
    Register._EDSCR.get (pipeReg.set () start.regs) = 0x02000002#32 := by
  have h1 := start_extra_facts.1
  have h2 := start_extra_facts.2.1
  show _update_EDSCR_Type_PipeAdv (Exception.edscrB start.regs) 1#1 = 0x02000002#32
  unfold Exception.edscrB
  rw [h1, h2]
  decide

private theorem el20_mdccsr :
    Register.MDCCSR_EL0.get (pipeReg.set () start.regs) = 0#64 :=
  start_extra_facts.2.1

/-- The witness satisfies `EdscrFixed`, so `pipeReg.set ()` is idempotent on it. -/
theorem el20State_edscr_fixed : EdscrFixed (pipeReg.set () start.regs) := by
  unfold EdscrFixed Exception.edscrB
  rw [el20_edscr, el20_mdccsr]
  decide

private theorem sys_feat_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r)
    (F : Feature) : featureAt r F = featureAt start.regs F := by
  unfold SysBaseline UserContentRegsEq at h
  have hf : r.FeatureImpl = (pipeReg.set () start.regs).FeatureImpl := by
    have := congrArg Regs.FeatureImpl h
    simpa [userContentOf, Register.SEE] using this
  exact featureAt_congr hf F

private theorem sys_b64_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r)
    (k : Bank_BitVec_64)
    (h1 : k ≠ .TPIDR_EL0) (h2 : k ≠ .TPIDR2_EL0) (h3 : k ≠ .SPSR_EL1) (h4 : k ≠ .SPSR_EL2) :
    r.bank_BitVec_64 k = start.regs.bank_BitVec_64 k := by
  unfold SysBaseline UserContentRegsEq at h
  have := congrArg (fun q : Regs => q.bank_BitVec_64 k) h
  simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR, RegMap.set,
    h1, h2, h3, h4] using this

private theorem sys_b32_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r)
    (k : Bank_BitVec_32) (hk : k ≠ ._EDSCR) :
    r.bank_BitVec_32 k = start.regs.bank_BitVec_32 k := by
  unfold SysBaseline UserContentRegsEq at h
  have := congrArg (fun q : Regs => q.bank_BitVec_32 k) h
  simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR, RegMap.set, hk] using this

private theorem sys_bBool_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r)
    (k : Bank_Bool) : r.bank_Bool k = start.regs.bank_Bool k := by
  unfold SysBaseline UserContentRegsEq at h
  have := congrArg (fun q : Regs => q.bank_Bool k) h
  simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this

private theorem sys_bInt_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r)
    (k : Bank_Int) (hk : k ≠ .SEE) : r.bank_Int k = start.regs.bank_Int k := by
  unfold SysBaseline UserContentRegsEq at h
  have := congrArg (fun q : Regs => q.bank_Int k) h
  simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR, RegMap.set, hk] using this

private theorem sys_edscr_eq {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r) :
    Register._EDSCR.get r = 0x02000002#32 := by
  unfold SysBaseline UserContentRegsEq at h
  have h1 : Register._EDSCR.get r = Register._EDSCR.get (pipeReg.set () start.regs) := by
    have := congrArg Register._EDSCR.get h
    simpa [userContentOf, Register.SEE, Register._EDSCR] using this
  exact h1.trans el20_edscr

private theorem sys_pstate_el {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r) :
    r.PSTATE.EL = 0#2 ∧ r.PSTATE.nRW = 0#1 := by
  unfold SysBaseline UserContentRegsEq at h
  have h1 : r.PSTATE.EL = start.regs.PSTATE.EL := by
    have := congrArg (fun q : Regs => q.PSTATE.EL) h
    simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
  have h2 : r.PSTATE.nRW = start.regs.PSTATE.nRW := by
    have := congrArg (fun q : Regs => q.PSTATE.nRW) h
    simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
  exact ⟨h1.trans rfl, h2.trans rfl⟩

private theorem el20_translationRegime {t : State}
    (h : SysBaseline (pipeReg.set () start.regs) t.regs) :
    Translate.runVal (TranslationRegime EL0) t = some .Regime_EL20 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hready0 := IsaWitness.Release.Instruction.Lanes.Split.ready
  have hrme : featureAt t.regs .FEAT_RME = false := by
    rw [sys_feat_eq h]; exact hready0.2.1
  rw [IsaWitness.Std.Leak.WalkRegime.runVal_regime t hrme]
  have hscr3 : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get start.regs :=
    sys_b64_eq h .SCR_EL3 (by decide) (by decide) (by decide) (by decide)
  have hhcr2 : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get start.regs :=
    sys_b64_eq h .HCR_EL2 (by decide) (by decide) (by decide) (by decide)
  have hscr : Register.SCR.get t.regs = Register.SCR.get start.regs :=
    sys_b32_eq h .SCR (by decide)
  have hps := sys_pstate_el h
  have hel3 : haveEL t.regs EL3 = true := by
    unfold haveEL; simp only [sys_feat_eq h]; exact hready0.2.2.1
  have htail := start_extra_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h64 : haveAArch64 t.regs = haveAArch64 start.regs := by
    unfold haveAArch64; simp only [sys_feat_eq h]
  have h32 : ∀ el, haveAArch32EL t.regs el = haveAArch32EL start.regs el := fun el => by
    unfold haveAArch32EL; simp only [sys_feat_eq h]
  have hel : ∀ el, haveEL t.regs el = haveEL start.regs el := fun el => by
    unfold haveEL; simp only [sys_feat_eq h]
  have hsg : scrGen t.regs = scrGen start.regs := by
    unfold scrGen; simp only [h64, hscr3, hscr]
  have hsb : IsaWitness.Std.Leak.WalkRegime.secBelowR t.regs =
      IsaWitness.Std.Leak.WalkRegime.secBelowR start.regs := by
    unfold IsaWitness.Std.Leak.WalkRegime.secBelowR; simp only [hel, hsg, h64, sys_feat_eq h]
  have heu : ∀ el, IsaWitness.Std.Leak.WalkRegime.elUsingR el t.regs =
      IsaWitness.Std.Leak.WalkRegime.elUsingR el start.regs := fun el => by
    unfold IsaWitness.Std.Leak.WalkRegime.elUsingR
    simp only [h32, hsb, h64, hel, sys_feat_eq h, hscr3, hhcr2]
  have hu3 : IsaWitness.Std.Leak.WalkRegime.elUsingR EL3 t.regs = false := by
    rw [heu]; exact htail.2
  have hhost : IsaWitness.Std.Leak.WalkRegime.host0R t.regs = true := by
    have h0 := htail.1
    unfold IsaWitness.Std.Leak.WalkRegime.host0R IsaWitness.Std.Leak.WalkRegime.el2EnabledR at h0 ⊢
    simpa only [sys_feat_eq h, heu, hel, hsb, hsg, hscr3, hhcr2] using h0
  unfold IsaWitness.Std.Leak.WalkRegime.regimeV IsaWitness.Std.Leak.WalkRegime.secV
  rw [hps.1, hel3, hu3, hhost, hscr3, hready0.2.2.2]
  rfl

private theorem el20_memPremises {t : State}
    (h : SysBaseline (pipeReg.set () start.regs) t.regs) : MemPremises t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hlse : featureAt t.regs .FEAT_LSE2 = true := by
    rw [sys_feat_eq h]; exact IsaWitness.ModelIface.Step.Leak.L3A.Mapped.memory.lse2
  have hmte : featureAt t.regs .FEAT_MTE2 = false := by
    rw [sys_feat_eq h]; exact IsaWitness.ModelIface.Step.Leak.L3A.Mapped.memory.noMTE2
  have hreg := el20_translationRegime h
  have hps := sys_pstate_el h
  have hsctlr : Register.SCTLR_EL2.get t.regs = Register.SCTLR_EL2.get start.regs :=
    sys_b64_eq h .SCTLR_EL2 (by decide) (by decide) (by decide) (by decide)
  have h32 : noAArch32Above t.regs :=
    ⟨by rw [sys_feat_eq h]; exact Instruction.Lanes.Split.ready.1.user.noAArch32Above.1,
     by rw [sys_feat_eq h]; exact Instruction.Lanes.Split.ready.1.user.noAArch32Above.2.1,
     by rw [sys_feat_eq h]; exact Instruction.Lanes.Split.ready.1.user.noAArch32Above.2.2⟩
  refine ⟨hlse, hmte, ?_⟩
  have ha := IsaWitness.ModelIface.Step.S3MemHelpers.Facts.alignmentEnforced_of_regime
    hps.1 h32 rfl hreg
  have hbeq : (ArmFull.Regime.Regime_EL20 == ArmFull.Regime.Regime_EL20) = true := by decide
  rw [hbeq, ite_eq_left rfl, hsctlr, start_extra_facts.2.2.1] at ha
  exact ha

private theorem el20_kmc {r : Regs} (h : SysBaseline (pipeReg.set () start.regs) r) :
    KernelMaintainedCfg r := by
  have hatoms : kernelMaintainedCfgAtoms.Holds r := by
    intro a ha
    have h0 := start_kmc_atoms.1 a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (BitVec.slice (Register._EDSCR.get r) 14 1 == 0#1) = true
      rw [sys_edscr_eq h]; decide
    · show (BitVec.slice (Register._EDSCR.get r) 21 1 == 0#1) = true
      rw [sys_edscr_eq h]; decide
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h .EDESR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h ._EDECCR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .OSECCR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h .EDECR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h .EDECR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h .EDECR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b32_eq h .EDECR (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .PMBLIMITR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .PMSCR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .PMSCR_EL2 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_bBool_eq h .SPESampleInFlight]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .BRBCR_EL1 (by decide) (by decide) (by decide) (by decide)]; exact h0
    · simp only [Atom.holds] at h0 ⊢
      rw [sys_b64_eq h .BRBCR_EL2 (by decide) (by decide) (by decide) (by decide)]; exact h0
  have hedscr : (Atom.sys32 ._EDSCR 0 6 1#6).holds r = true ∨
      (Atom.sys32 ._EDSCR 0 6 2#6).holds r = true := Or.inr (by
    show (BitVec.slice (Register._EDSCR.get r) 0 6 == 2#6) = true
    rw [sys_edscr_eq h]; decide)
  have hmair : MairEncodingsWellFormed r := by
    intro i hi
    have h0 := start_kmc_atoms.2.1 ⟨i, hi⟩
    have hm1 : Register.MAIR_EL1.get r = Register.MAIR_EL1.get start.regs :=
      sys_b64_eq h .MAIR_EL1 (by decide) (by decide) (by decide) (by decide)
    have hm2 : Register.MAIR_EL2.get r = Register.MAIR_EL2.get start.regs :=
      sys_b64_eq h .MAIR_EL2 (by decide) (by decide) (by decide) (by decide)
    have hm3 : Register.MAIR_EL3.get r = Register.MAIR_EL3.get start.regs :=
      sys_b64_eq h .MAIR_EL3 (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, ?_⟩
    · unfold MairByteOk at h0 ⊢
      have h1 := h0.1; simpa only [hm1, sys_feat_eq h] using h1
    · unfold MairByteOk at h0 ⊢
      have h2 := h0.2.1; simpa only [hm2, sys_feat_eq h] using h2
    · unfold MairByteOk at h0 ⊢
      have h3 := h0.2.2; simpa only [hm3, sys_feat_eq h] using h3
  have he0pd : EL0E0pd1 r := by
    have h0 := start_kmc_atoms.2.2
    have hfi : r.FeatureImpl = start.regs.FeatureImpl := by
      unfold SysBaseline UserContentRegsEq at h
      have := congrArg Regs.FeatureImpl h
      simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
    have hscr3 := sys_b64_eq h .SCR_EL3 (by decide) (by decide) (by decide) (by decide)
    have hhcr2 := sys_b64_eq h .HCR_EL2 (by decide) (by decide) (by decide) (by decide)
    have htcr1 := sys_b64_eq h .TCR_EL1 (by decide) (by decide) (by decide) (by decide)
    have htcr2 := sys_b64_eq h .TCR_EL2 (by decide) (by decide) (by decide) (by decide)
    have hscr := sys_b32_eq h .SCR (by decide)
    unfold EL0E0pd1 at h0 ⊢
    simpa only [hfi, hscr3, hhcr2, htcr1, htcr2, hscr] using h0
  exact ⟨hatoms, hedscr, hmair, he0pd⟩

private theorem el20_dataAbortReady {t : State}
    (h : SysBaseline (pipeReg.set () start.regs) t.regs) : DataAbortReady t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hbase := IsaWitness.Release.Instruction.Lanes.Split.debug_off
  have hready0 := IsaWitness.Release.Instruction.Lanes.Split.ready
  have huser0 := hready0.1.user
  have hps := sys_pstate_el h
  have hscr3 : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get start.regs :=
    sys_b64_eq h .SCR_EL3 (by decide) (by decide) (by decide) (by decide)
  have hnpmu : Register.NUM_PMU_COUNTERS.get t.regs = Register.NUM_PMU_COUNTERS.get start.regs :=
    sys_bInt_eq h .NUM_PMU_COUNTERS (by decide)
  have hel3 : haveEL t.regs EL3 = haveEL start.regs EL3 := by
    unfold haveEL; simp [sys_feat_eq h]
  have hsec : SecurityEncodingValid t.regs := by
    intro hrme; rw [sys_feat_eq h, hready0.2.1] at hrme; cases hrme
  have hpmu : PmuCountersWellFormed t.regs := by
    unfold PmuCountersWellFormed
    rw [hnpmu]; exact huser0.pmuCounters
  have huser : Debug.UserCtx t :=
    ⟨hps.1, hps.2,
     ⟨by rw [sys_feat_eq h]; exact huser0.noAArch32Above.1,
      by rw [sys_feat_eq h]; exact huser0.noAArch32Above.2.1,
      by rw [sys_feat_eq h]; exact huser0.noAArch32Above.2.2⟩,
     hsec,
     by rw [sys_feat_eq h]; exact huser0.aa64el0,
     hpmu⟩
  have hns : NonSecureCycle t.regs :=
    ⟨by rw [sys_feat_eq h]; exact hready0.2.1,
     by rw [hel3]; exact hready0.2.2.1,
     by rw [hscr3]; exact hready0.2.2.2⟩
  have hkmc : KernelMaintainedCfg t.regs := el20_kmc h
  have hmdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get start.regs :=
    sys_b64_eq h .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide)
  have hoseccr : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get start.regs :=
    sys_b64_eq h .OSECCR_EL1 (by decide) (by decide) (by decide) (by decide)
  have hedecr : Register.EDECR.get t.regs = Register.EDECR.get start.regs :=
    sys_b32_eq h .EDECR (by decide)
  have hspe : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get start.regs :=
    sys_bBool_eq h .SPESampleInFlight
  have hmdccsr : Register.MDCCSR_EL0.get t.regs = 0#64 :=
    (sys_b64_eq h .MDCCSR_EL0 (by decide) (by decide) (by decide) (by decide)).trans
      start_extra_facts.2.1
  have hedscrB : Exception.edscrB t.regs = 0x02000002#32 := by
    unfold Exception.edscrB
    rw [sys_edscr_eq h, hmdccsr]
    decide
  have hdebug : Debug.Off t := {
    mdscr := ⟨by rw [hmdscr]; exact hbase.mdscr.1, by rw [hmdscr]; exact hbase.mdscr.2⟩
    noHalt := {
      edscr := ⟨_, IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edscr_answers t,
        by rw [hedscrB]; decide,
        by rw [hedscrB]; decide,
        Or.inr (by rw [hedscrB]; decide)⟩
      edeccr := by
        have ha := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config.edeccr_answers t
        rwa [show BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32 = 0#32 by
          rw [hoseccr]; exact start_extra_facts.2.2.2.1] at ha
      edecr := ⟨by rw [hedecr]; exact hbase.noHalt.edecr.1,
        by rw [hedecr]; exact hbase.noHalt.edecr.2.1,
        by rw [hedecr]; exact hbase.noHalt.edecr.2.2.1,
        by rw [hedecr]; exact hbase.noHalt.edecr.2.2.2⟩ }
    speOff := IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs huser hns hkmc
    speIdle := by rw [hspe]; exact hbase.speIdle
    brbeOff := IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs huser hns hkmc }
  have hbtt : t.regs.Branchtypetaken = start.regs.Branchtypetaken := by
    unfold SysBaseline UserContentRegsEq at h
    have := congrArg (fun q : Regs => q.Branchtypetaken) h
    simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
  have hemu : t.regs.«__emulator_termination_opcode» =
      start.regs.«__emulator_termination_opcode» := by
    unfold SysBaseline UserContentRegsEq at h
    have := congrArg (fun q : Regs => q.«__emulator_termination_opcode») h
    simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
  have hedesr : Register.EDESR.get t.regs = Register.EDESR.get start.regs :=
    sys_b32_eq h .EDESR (by decide)
  have hready : CycleExecReady t :=
    ⟨⟨hdebug, huser,
      ⟨by unfold EmulatorTerminationOff; rw [hemu]; exact hready0.1.cycle.1,
       by unfold EdesrZero; rw [hedesr]; exact hready0.1.cycle.2⟩,
      by unfold BttNotReset; rw [hbtt]; exact hready0.1.btt⟩,
     hns⟩
  have hf := start_extra_facts.2.2.2.2
  have hlcfg : Exception.EntryLivenessConfig t.regs := by
    refine ⟨by rw [sys_feat_eq h]; exact huser0.aa64el0,
      by rw [sys_feat_eq h]; exact hf.2.1,
      ⟨by rw [sys_feat_eq h]; exact huser0.noAArch32Above.1,
       by rw [sys_feat_eq h]; exact huser0.noAArch32Above.2.1,
       by rw [sys_feat_eq h]; exact huser0.noAArch32Above.2.2⟩,
      by rw [sys_feat_eq h]; exact hf.2.2.1,
      by rw [sys_feat_eq h]; exact hready0.2.1,
      by rw [sys_feat_eq h]; exact hf.2.2.2.1,
      by rw [sys_feat_eq h]; exact hf.1,
      by rw [sys_feat_eq h]; exact hf.2.2.2.2.1, ?_⟩
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength
    have hvl : Register.__max_implemented_sveveclen.get t.regs =
        Register.__max_implemented_sveveclen.get start.regs :=
      sys_bInt_eq h .__max_implemented_sveveclen (by decide)
    have hsmvl : Register.__max_implemented_smeveclen.get t.regs =
        Register.__max_implemented_smeveclen.get start.regs :=
      sys_bInt_eq h .__max_implemented_smeveclen (by decide)
    have hsme : featureAt t.regs .FEAT_SME = false := by rw [sys_feat_eq h]; exact hf.2.2.1
    refine ⟨by rw [hvl, hsmvl, sys_feat_eq h .FEAT_SME_FA64]; exact hf.2.2.2.2.2.2.2.1,
      fun hs => by rw [hsme] at hs; cases hs⟩
  have henc : t.regs.«__ThisInstrEnc» = start.regs.«__ThisInstrEnc» := by
    unfold SysBaseline UserContentRegsEq at h
    have := congrArg (fun q : Regs => q.«__ThisInstrEnc») h
    simpa [userContentOf, Register.SEE, pipeReg, Register._EDSCR] using this
  exact ⟨hready, hlcfg,
    by rw [sys_feat_eq h]; exact hf.2.2.2.2.2.1,
    by rw [sys_feat_eq h]; exact hf.2.2.2.2.2.2.1,
    by rw [henc]; intro hT; have hnot := hf.2.2.2.2.2.2.2.2.1; rw [hT] at hnot; cases hnot⟩

private theorem sysBaseline_refl (r : Regs) : SysBaseline r r := by
  unfold SysBaseline UserContentRegsEq
  have hsee : Register.SEE.set (Register.SEE.get r) r = r := by
    show { r with bank_Int := r.bank_Int.set .SEE (r.bank_Int .SEE) } = r
    rw [regMap_set_self]
  rw [hsee]
  unfold userContentOf
  have ht1 : Register.TPIDR_EL0.set (Register.TPIDR_EL0.get r) r = r := by
    show { r with bank_BitVec_64 :=
      r.bank_BitVec_64.set .TPIDR_EL0 (r.bank_BitVec_64 .TPIDR_EL0) } = r
    rw [regMap_set_self]
  have ht2 : Register.TPIDR2_EL0.set (Register.TPIDR2_EL0.get r) r = r := by
    show { r with bank_BitVec_64 :=
      r.bank_BitVec_64.set .TPIDR2_EL0 (r.bank_BitVec_64 .TPIDR2_EL0) } = r
    rw [regMap_set_self]
  have hs1 : Register.SPSR_EL1.set
      (withUserBits (Register.SPSR_EL1.get r) (Register.SPSR_EL1.get r)) r = r := by
    rw [withUserBits_self]
    show { r with bank_BitVec_64 :=
      r.bank_BitVec_64.set .SPSR_EL1 (r.bank_BitVec_64 .SPSR_EL1) } = r
    rw [regMap_set_self]
  have hs2 : Register.SPSR_EL2.set
      (withUserBits (Register.SPSR_EL2.get r) (Register.SPSR_EL2.get r)) r = r := by
    rw [withUserBits_self]
    show { r with bank_BitVec_64 :=
      r.bank_BitVec_64.set .SPSR_EL2 (r.bank_BitVec_64 .SPSR_EL2) } = r
    rw [regMap_set_self]
  dsimp only
  rw [ht1, ht2, hs1, hs2]

/-- Concrete GB10 VHE EL20 inhabitant of `NoBti ∧ LoadTableInv` (closes WS4 MED-2 / O7). -/
theorem el20State_noBti_loadTableInv :
    NoBti (pipeReg.set () start.regs) ∧
    LoadTableInv (pipeReg.set () start.regs) (fun _ => True)
      ({ start with regs := pipeReg.set () start.regs } : State) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hbase := IsaWitness.Release.Instruction.Lanes.Split.debug_off
  have hready0 := IsaWitness.Release.Instruction.Lanes.Split.ready
  have hf := start_extra_facts.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbti : NoBti (pipeReg.set () start.regs) := by
    intro s hs
    have hbt : s.regs.PSTATE.BTYPE = 0#2 := by rw [hs]; exact hf.1
    simp [btiFault, hbt]
  have hrefl : SysBaseline (pipeReg.set () start.regs) (pipeReg.set () start.regs) :=
    sysBaseline_refl (pipeReg.set () start.regs)
  have hinv : LoadTableInv (pipeReg.set () start.regs) (fun _ => True)
      ({ start with regs := pipeReg.set () start.regs } : State) := {
    tables := fun _ _ _ _ _ _ _ _ => trivial
    baseline := hrefl
    el20 := fun _ h => el20_translationRegime h
    mde := by
      have hm := sys_b64_eq hrefl .MDSCR_EL1 (by decide) (by decide) (by decide) (by decide)
      show _get_MDSCR_EL1_Type_MDE
        ((pipeReg.set () start.regs).bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [hm]; exact hbase.mdscr.2
    hde := by rw [el20_edscr]; decide
    tlbOff := by
      have ht := sys_bBool_eq hrefl .__tlb_enabled
      show (pipeReg.set () start.regs).bank_Bool .__tlb_enabled = false
      rw [ht]; exact hf.2.1
    rmeOff := by rw [sys_feat_eq hrefl]; exact hready0.2.1
    memPrem := fun _ h => el20_memPremises h
    abortReady := fun _ h => el20_dataAbortReady h
    noSPE := by
      have hs := sys_bBool_eq hrefl .SPESampleInFlight
      show (pipeReg.set () start.regs).bank_Bool .SPESampleInFlight = false
      rw [hs]; exact hbase.speIdle
    eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
      (IsaWitness.Export.C3.cfgAtSharedWalkControls
        ({ start with regs := pipeReg.set () start.regs } : State) va₁ va₂ c₁ c₂ h₁ h₂).2.1 }
  exact ⟨hbti, hinv⟩

/-- Unconditional concrete non-vacuity witness for the discharged load / LDP rules (WS4 MED-2 /
O7): for any public view `pub` that treats `X0` as secret (`Loc.gpr ⟨0, by decide⟩ ∉ pub`), there
exist two concrete GB10 EL20 states `s₁, s₂` with distinct secret `X0` (`s₂.regs ≠ s₁.regs`),
`EdscrFixed s₁.regs`, `NoBti s₁.regs`, and `SLow ⟨aluLab pub (fun _ => True),
LoadTableInv s₁.regs (fun _ => True)⟩ s₁ s₂`. -/
theorem el20State_distinct_secret_pair (pub : List Loc)
    (hX0 : Loc.gpr ⟨0, by decide⟩ ∉ pub) :
    ∃ s₁ s₂ : State, s₂.regs ≠ s₁.regs ∧ EdscrFixed s₁.regs ∧ NoBti s₁.regs ∧
      SLow ⟨aluLab pub (fun _ => True), LoadTableInv s₁.regs (fun _ => True)⟩ s₁ s₂ := by
  let s₁ : State := { start with regs := pipeReg.set () start.regs }
  let r₂ : Regs :=
    { s₁.regs with gpr := s₁.regs.gpr.set 0 (s₁.regs.gpr[0] ^^^ 1#64) (by decide) }
  let s₂ : State := { s₁ with regs := r₂ }
  have hne : s₂.regs ≠ s₁.regs := by
    intro heq
    have h0 : r₂.gpr[0] = s₁.regs.gpr[0] := congrArg (fun q : Regs => q.gpr[0]) heq
    simp only [r₂, Vector.getElem_set_self] at h0
    have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) h0
    simp only [BitVec.getLsbD_xor] at hb
    cases s₁.regs.gpr[0].getLsbD 0 <;> simp at hb
  have hbase : SysBaseline s₁.regs r₂ := by
    unfold SysBaseline UserContentRegsEq
    have hsee : Register.SEE.set (Register.SEE.get r₂) s₁.regs = s₁.regs := by
      show { s₁.regs with bank_Int := s₁.regs.bank_Int.set .SEE (s₁.regs.bank_Int .SEE) } = s₁.regs
      rw [regMap_set_self]
    rw [hsee]
    unfold userContentOf
    have hbaseEq : { s₁.regs with
        gpr := r₂.gpr, SP_EL0 := r₂.SP_EL0, _Z := r₂._Z, _P := r₂._P, _ZA := r₂._ZA,
        _FFR := r₂._FFR, _ZT0 := r₂._ZT0, FPSR := r₂.FPSR, FPCR := r₂.FPCR,
        PSTATE := { s₁.regs.PSTATE with
          N := r₂.PSTATE.N, Z := r₂.PSTATE.Z, C := r₂.PSTATE.C, V := r₂.PSTATE.V,
          TCO := r₂.PSTATE.TCO, DIT := r₂.PSTATE.DIT, SSBS := r₂.PSTATE.SSBS } } = r₂ := rfl
    dsimp only
    rw [hbaseEq]
    have ht1 : Register.TPIDR_EL0.set (Register.TPIDR_EL0.get r₂) r₂ = r₂ := by
      show { r₂ with bank_BitVec_64 :=
        r₂.bank_BitVec_64.set .TPIDR_EL0 (r₂.bank_BitVec_64 .TPIDR_EL0) } = r₂
      rw [regMap_set_self]
    have ht2 : Register.TPIDR2_EL0.set (Register.TPIDR2_EL0.get r₂) r₂ = r₂ := by
      show { r₂ with bank_BitVec_64 :=
        r₂.bank_BitVec_64.set .TPIDR2_EL0 (r₂.bank_BitVec_64 .TPIDR2_EL0) } = r₂
      rw [regMap_set_self]
    have hs1 : Register.SPSR_EL1.set
        (withUserBits (Register.SPSR_EL1.get s₁.regs) (Register.SPSR_EL1.get r₂)) r₂ = r₂ := by
      change Register.SPSR_EL1.set
          (withUserBits (Register.SPSR_EL1.get r₂) (Register.SPSR_EL1.get r₂)) r₂ = r₂
      rw [withUserBits_self]
      show { r₂ with bank_BitVec_64 :=
        r₂.bank_BitVec_64.set .SPSR_EL1 (r₂.bank_BitVec_64 .SPSR_EL1) } = r₂
      rw [regMap_set_self]
    have hs2 : Register.SPSR_EL2.set
        (withUserBits (Register.SPSR_EL2.get s₁.regs) (Register.SPSR_EL2.get r₂)) r₂ = r₂ := by
      change Register.SPSR_EL2.set
          (withUserBits (Register.SPSR_EL2.get r₂) (Register.SPSR_EL2.get r₂)) r₂ = r₂
      rw [withUserBits_self]
      show { r₂ with bank_BitVec_64 :=
        r₂.bank_BitVec_64.set .SPSR_EL2 (r₂.bank_BitVec_64 .SPSR_EL2) } = r₂
      rw [regMap_set_self]
    rw [ht1, ht2, hs1, hs2]
  obtain ⟨hbti, hinv1⟩ := el20State_noBti_loadTableInv
  have hbti2 : NoBti r₂ := by
    intro s hs
    have hbt : s.regs.PSTATE.BTYPE = 0#2 := by
      rw [hs]; exact start_extra_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [btiFault, hbt]
  have hlow : Low (aluLab pub (fun _ => True)) s₁ s₂ := by
    refine ⟨?_, rfl, rfl, fun _ _ => rfl, hbti, hbti2⟩
    intro l hl
    have hneq : l ≠ Loc.gpr ⟨0, by decide⟩ := fun h => hX0 (h ▸ hl)
    show l.copy s₁.regs r₂ = r₂
    cases l with
    | gpr i =>
      have hi : i.val ≠ 0 := fun h => hneq (congrArg Loc.gpr (Fin.ext h))
      show { r₂ with gpr := r₂.gpr.set i.val s₁.regs.gpr[i.val] i.isLt } = r₂
      have hg : s₁.regs.gpr[i.val] = r₂.gpr[i.val] := by
        simp [r₂, Vector.getElem_set_ne (by decide) i.isLt (Ne.symm hi)]
      rw [hg, Vector.set_getElem_self]
    | nzcv => rfl
    | pstate f => cases f <;> simp [Loc.copy, r₂, PField.get, PField.set]
    | z i => simp [Loc.copy, r₂, Vector.set_getElem_self]
    | vlow i =>
      have hv : ((s₁.regs._Z[i.val] &&& ~~~vlowMask) ||| (s₁.regs._Z[i.val] &&& vlowMask)) =
          s₁.regs._Z[i.val] := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
          decide_true, Bool.true_and]
        cases s₁.regs._Z[i.val].getLsbD k <;> cases vlowMask.getLsbD k <;> rfl
      simp [Loc.copy, r₂, hv]
    | p i => simp [Loc.copy, r₂, Vector.set_getElem_self]
    | field f => cases f <;> rfl
    | bBitVec_64 _ | bBitVec_32 _ | bBool _ | bInt _ | bBitVec_1 _ | bBitVec_2 _
    | bBitVec_4 _ | bBitVec_8 _ | bBitVec_16 _ | bBitVec_56 _ | bBitVec_128 _
    | bVector_BitVec_32_16 _ | bVector_BitVec_32_4 _ | bVector_BitVec_64_32 _
    | bVector_BitVec_64_16 _ | bVector_BitVec_64_4 _ | bVector_BitVec_32_31 _
    | bVector_Bool_32 _ | bVector_BitVec_64_64 _ | bOption_InterruptID _
    | bVector_BitVec_64_7 _ | bSignal _ =>
      simp [Loc.copy, r₂, regMap_set_self]
  have hinv2 : LoadTableInv s₁.regs (fun _ => True) s₂ := {
    tables := fun _ _ _ _ _ _ _ _ => trivial
    baseline := hbase
    el20 := hinv1.el20
    mde := hinv1.mde
    hde := hinv1.hde
    tlbOff := hinv1.tlbOff
    rmeOff := hinv1.rmeOff
    memPrem := hinv1.memPrem
    abortReady := hinv1.abortReady
    noSPE := hinv1.noSPE
    eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
      (IsaWitness.Export.C3.cfgAtSharedWalkControls s₂ va₁ va₂ c₁ c₂ h₁ h₂).2.1 }
  exact ⟨s₁, s₂, hne, el20State_edscr_fixed, hbti, hlow, hinv1, hinv2⟩

theorem publicWithoutX0 : ∃ pub : List Loc, Loc.gpr ⟨0, by decide⟩ ∉ pub :=
  ⟨[.field ._PC, .field .FeatureImpl], by decide⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
