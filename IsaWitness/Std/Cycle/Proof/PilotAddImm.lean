/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
public import IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
public import IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.Arch.Debug.Internal.Off.Profile
public import IsaWitness.Std.Arch.Debug.Internal.Off.SpePre
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import IsaWitness.Std.Arch.Debug.Internal.Config

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.CyclePrefix IsaWitness.Std.UserView.CycleAddress
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Forms.AddSubImm
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.ProjectionFrame
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! ## Private helpers (G6-clean: zero public helper defs) -/

theorem userReadyCycle_to_stepReady {s : State} (h : UserReadyCycle s)
    (hbtt : BttNotReset s.regs) : StepReady s where
  off := h.cfg.debugOff
  user := {
    el0 := h.el0
    aarch64 := h.aarch64
    noAArch32Above := h.noAArch32Above
    securityEncoding := h.securityEncoding
    aa64el0 := h.aa64el0
    pmuCounters := h.census.pmuCounters
  }
  cycle := h.cfg.cycleReady
  btt := hbtt

private theorem pipe_edscr_bits (raw : BitVec 32) (ch : BitVec 2) :
    let v := _update_EDSCR_Type_PipeAdv (Sail.BitVec.updateSubrange raw 30 29 ch) 1#1
    v.extractLsb' 14 1 = raw.extractLsb' 14 1 ∧
    v.extractLsb' 21 1 = raw.extractLsb' 21 1 ∧
    v.extractLsb' 0 6 = raw.extractLsb' 0 6 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i hi
    have : i = 0 := by omega
    subst this
    simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  · ext i hi
    have : i = 0 := by omega
    subst this
    simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  · ext i hi
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange,
        Sail.BitVec.updateSubrange', BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

/-- MAIR well-formedness reads only `FeatureImpl` and the three MAIR registers. -/
theorem mair_congr {r1 r2 : Regs} (hf : r2.FeatureImpl = r1.FeatureImpl)
    (hm1 : r2.bank_BitVec_64 .MAIR_EL1 = r1.bank_BitVec_64 .MAIR_EL1)
    (hm2 : r2.bank_BitVec_64 .MAIR_EL2 = r1.bank_BitVec_64 .MAIR_EL2)
    (hm3 : r2.bank_BitVec_64 .MAIR_EL3 = r1.bank_BitVec_64 .MAIR_EL3)
    (h : MairEncodingsWellFormed r1) : MairEncodingsWellFormed r2 := by
  have h1 : Register.MAIR_EL1.get r2 = Register.MAIR_EL1.get r1 := hm1
  have h2 : Register.MAIR_EL2.get r2 = Register.MAIR_EL2.get r1 := hm2
  have h3 : Register.MAIR_EL3.get r2 = Register.MAIR_EL3.get r1 := hm3
  have hfeat : ∀ f, featureAt r2 f = featureAt r1 f := fun f => by simp [featureAt, hf]
  intro i hi
  have hh := h i hi
  unfold MairByteOk at hh ⊢
  rw [h1, h2, h3]
  simp only [hfeat]
  exact hh

theorem kernelCfg_pipe (r : Regs) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (pipeRegister.set () r) := by
  have hb := pipe_edscr_bits (Register._EDSCR.get r) (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)
  have h14 : ((pipeRegister.set () r).bank_BitVec_32 ._EDSCR).extractLsb' 14 1 =
      (r.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 := hb.1
  have h21 : ((pipeRegister.set () r).bank_BitVec_32 ._EDSCR).extractLsb' 21 1 =
      (r.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 := hb.2.1
  have h06 : ((pipeRegister.set () r).bank_BitVec_32 ._EDSCR).extractLsb' 0 6 =
      (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 := hb.2.2
  refine ⟨?_, ?_, mair_congr rfl rfl rfl rfl h.mair,
    EL0E0pd1.congr rfl rfl rfl rfl rfl
      (by simp [pipeRegister, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]) h.e0pd1⟩
  · intro a ha
    have hold := h.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Atom.holds, h14] using hold
    · simpa [Atom.holds, h21] using hold
    all_goals
      simpa [Atom.holds, pipeRegister, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set] using hold
  · rcases h.edscrNonDebug with h1 | h2
    · exact Or.inl (by simpa [Atom.holds, h06] using h1)
    · exact Or.inr (by simpa [Atom.holds, h06] using h2)

theorem fetchWord_Pipe (s : State) (va : BitVec 64) :
    fetchWord? (W pipeRegister () s) va = fetchWord? s va := by
  unfold fetchWord? el0FetchByte?
  simp only [CyclePrefix.cfgAt_Pipe]
  rfl

theorem cfgAt_AdvanceIT (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceIT b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _))]
  rfl

theorem cfgAt_AdvanceSS (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceSS b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _))]
  rfl

theorem fetchWord_AdvanceIT (s : State) (b : Bool) (va : BitVec 64) :
    fetchWord? (W Register.ShouldAdvanceIT b s) va = fetchWord? s va := by
  unfold fetchWord? el0FetchByte?
  simp only [cfgAt_AdvanceIT]
  rfl

theorem fetchWord_AdvanceSS (s : State) (b : Bool) (va : BitVec 64) :
    fetchWord? (W Register.ShouldAdvanceSS b s) va = fetchWord? s va := by
  unfold fetchWord? el0FetchByte?
  simp only [cfgAt_AdvanceSS]
  rfl

theorem fetchWord_same {s t : State} (h : Exception.Drive.Same s t) (va : BitVec 64) :
    fetchWord? t va = fetchWord? s va := by
  unfold fetchWord? el0FetchByte?
  have hc : ∀ a, cfgAt t a = cfgAt s a := fun a => cfgAt_regs_only s t a h.1
  have hm : memOf t = memOf s := by unfold memOf; rw [h.2.1]
  simp only [hc, hm, h.2.1]

theorem restore_cycleAmbient_eq {r1 r2 : Regs}
    (h : Footprint.restore CycleAmbient r1 r2 = r1) :
    r2.PSTATE = r1.PSTATE ∧
    r2._PC = r1._PC ∧
    r2.FeatureImpl = r1.FeatureImpl ∧
    r2.TSTATE = r1.TSTATE ∧
    r2.__emulator_termination_opcode = r1.__emulator_termination_opcode ∧
    r2.Branchtypetaken = r1.Branchtypetaken ∧
    r2.__ThisInstrEnc = r1.__ThisInstrEnc ∧
    r2.__BranchTaken = r1.__BranchTaken ∧
    r2.ShouldAdvanceIT = r1.ShouldAdvanceIT ∧
    r2.ShouldAdvanceSS = r1.ShouldAdvanceSS ∧
    r2.bank_Int .SEE = r1.bank_Int .SEE ∧
    r2.bank_BitVec_32 .EDESR = r1.bank_BitVec_32 .EDESR ∧
    r2.bank_BitVec_32 ._EDECCR = r1.bank_BitVec_32 ._EDECCR ∧
    r2.bank_BitVec_32 .EDECR = r1.bank_BitVec_32 .EDECR ∧
    r2.bank_BitVec_64 .OSECCR_EL1 = r1.bank_BitVec_64 .OSECCR_EL1 ∧
    r2.bank_BitVec_64 .MDSCR_EL1 = r1.bank_BitVec_64 .MDSCR_EL1 ∧
    r2.bank_BitVec_64 .PMBLIMITR_EL1 = r1.bank_BitVec_64 .PMBLIMITR_EL1 ∧
    r2.bank_BitVec_64 .PMSCR_EL1 = r1.bank_BitVec_64 .PMSCR_EL1 ∧
    r2.bank_BitVec_64 .PMSCR_EL2 = r1.bank_BitVec_64 .PMSCR_EL2 ∧
    r2.bank_BitVec_64 .BRBCR_EL1 = r1.bank_BitVec_64 .BRBCR_EL1 ∧
    r2.bank_BitVec_64 .BRBCR_EL2 = r1.bank_BitVec_64 .BRBCR_EL2 ∧
    r2.bank_BitVec_64 .SCR_EL3 = r1.bank_BitVec_64 .SCR_EL3 ∧
    r2.bank_Bool .SPESampleInFlight = r1.bank_Bool .SPESampleInFlight := by
  have hp := congrArg Regs.PSTATE h
  have hpc := congrArg Regs._PC h
  have hf := congrArg Regs.FeatureImpl h
  have hts := congrArg Regs.TSTATE h
  have hem := congrArg Regs.__emulator_termination_opcode h
  have hbtt := congrArg Regs.Branchtypetaken h
  have henc := congrArg Regs.__ThisInstrEnc h
  have hbt := congrArg Regs.__BranchTaken h
  have hit := congrArg Regs.ShouldAdvanceIT h
  have hss := congrArg Regs.ShouldAdvanceSS h
  have hsee := congrArg (fun r : Regs => r.bank_Int .SEE) h
  have hedesr := congrArg (fun r : Regs => r.bank_BitVec_32 .EDESR) h
  have hedeccr := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDECCR) h
  have hedecr := congrArg (fun r : Regs => r.bank_BitVec_32 .EDECR) h
  have hoseccr := congrArg (fun r : Regs => r.bank_BitVec_64 .OSECCR_EL1) h
  have hmdscr := congrArg (fun r : Regs => r.bank_BitVec_64 .MDSCR_EL1) h
  have hpmbl := congrArg (fun r : Regs => r.bank_BitVec_64 .PMBLIMITR_EL1) h
  have hpm1 := congrArg (fun r : Regs => r.bank_BitVec_64 .PMSCR_EL1) h
  have hpm2 := congrArg (fun r : Regs => r.bank_BitVec_64 .PMSCR_EL2) h
  have hbr1 := congrArg (fun r : Regs => r.bank_BitVec_64 .BRBCR_EL1) h
  have hbr2 := congrArg (fun r : Regs => r.bank_BitVec_64 .BRBCR_EL2) h
  have hscr := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) h
  have hspe := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) h
  simp only [Footprint.restore, CycleAmbient, List.foldl_cons, List.foldl_nil, Loc.copy, RegMap.set] at hp hpc hf hts hem hbtt henc hbt hit hss hsee hedesr hedeccr hedecr hoseccr hmdscr hpmbl hpm1 hpm2 hbr1 hbr2 hscr hspe
  exact ⟨hp, hpc, hf, hts, hem, hbtt, henc, hbt, hit, hss, hsee, hedesr, hedeccr, hedecr,
    hoseccr, hmdscr, hpmbl, hpm1, hpm2, hbr1, hbr2, hscr, hspe⟩

private theorem restore_cycleAmbient_census {r1 r2 : Regs}
    (h : Footprint.restore CycleAmbient r1 r2 = r1) :
    r2.bank_Int = r1.bank_Int ∧
    r2.bank_BitVec_64 .DCZID_EL0 = r1.bank_BitVec_64 .DCZID_EL0 ∧
    r2.bank_BitVec_64 .BRBIDR0_EL1 = r1.bank_BitVec_64 .BRBIDR0_EL1 ∧
    r2.bank_BitVec_64 .GPCCR_EL3 = r1.bank_BitVec_64 .GPCCR_EL3 ∧
    r2.bank_BitVec_64 .MAIR_EL1 = r1.bank_BitVec_64 .MAIR_EL1 ∧
    r2.bank_BitVec_64 .MAIR_EL2 = r1.bank_BitVec_64 .MAIR_EL2 ∧
    r2.bank_BitVec_64 .MAIR_EL3 = r1.bank_BitVec_64 .MAIR_EL3 ∧
    r2.bank_BitVec_64 .TCR_EL1 = r1.bank_BitVec_64 .TCR_EL1 ∧
    r2.bank_BitVec_64 .TCR_EL2 = r1.bank_BitVec_64 .TCR_EL2 ∧
    r2.bank_BitVec_64 .TCR_EL3 = r1.bank_BitVec_64 .TCR_EL3 ∧
    r2.bank_BitVec_64 .VTCR_EL2 = r1.bank_BitVec_64 .VTCR_EL2 ∧
    r2.bank_BitVec_64 .TCR2_EL1 = r1.bank_BitVec_64 .TCR2_EL1 ∧
    r2.bank_BitVec_64 .TCR2_EL2 = r1.bank_BitVec_64 .TCR2_EL2 ∧
    r2.bank_BitVec_64 .SCR_EL3 = r1.bank_BitVec_64 .SCR_EL3 := by
  have hi := congrArg Regs.bank_Int h
  have hdcz := congrArg (fun r : Regs => r.bank_BitVec_64 .DCZID_EL0) h
  have hbrb := congrArg (fun r : Regs => r.bank_BitVec_64 .BRBIDR0_EL1) h
  have hgp := congrArg (fun r : Regs => r.bank_BitVec_64 .GPCCR_EL3) h
  have hm1 := congrArg (fun r : Regs => r.bank_BitVec_64 .MAIR_EL1) h
  have hm2 := congrArg (fun r : Regs => r.bank_BitVec_64 .MAIR_EL2) h
  have hm3 := congrArg (fun r : Regs => r.bank_BitVec_64 .MAIR_EL3) h
  have ht1 := congrArg (fun r : Regs => r.bank_BitVec_64 .TCR_EL1) h
  have ht2 := congrArg (fun r : Regs => r.bank_BitVec_64 .TCR_EL2) h
  have ht3 := congrArg (fun r : Regs => r.bank_BitVec_64 .TCR_EL3) h
  have hvt := congrArg (fun r : Regs => r.bank_BitVec_64 .VTCR_EL2) h
  have ht21 := congrArg (fun r : Regs => r.bank_BitVec_64 .TCR2_EL1) h
  have ht22 := congrArg (fun r : Regs => r.bank_BitVec_64 .TCR2_EL2) h
  have hscr := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) h
  simp only [Footprint.restore, CycleAmbient, List.foldl_cons, List.foldl_nil, Loc.copy, RegMap.set] at hi hdcz hbrb hgp hm1 hm2 hm3 ht1 ht2 ht3 hvt ht21 ht22 hscr
  exact ⟨hi, hdcz, hbrb, hgp, hm1, hm2, hm3, ht1, ht2, ht3, hvt, ht21, ht22, hscr⟩

private theorem kernelCfg_of_cycleAmbient {r1 r2 : Regs}
    (h : Footprint.restore CycleAmbient r1 r2 = r1)
    (hed : Register._EDSCR.get r2 = Register._EDSCR.get r1)
    (hk : KernelMaintainedCfg r1) : KernelMaintainedCfg r2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hedesr, hedeccr, hedecr, hoseccr, hmdscr,
    hpmbl, hpm1, hpm2, hbr1, hbr2, _, hspe⟩ := restore_cycleAmbient_eq h
  have hed' : r2.bank_BitVec_32 ._EDSCR = r1.bank_BitVec_32 ._EDSCR := hed
  obtain ⟨_, _, _, _, hm1, hm2, hm3, ht1, ht2, _, _, _, _, hscr3⟩ := restore_cycleAmbient_census h
  have hhcr := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) h
  have hscr := congrArg (fun r : Regs => r.bank_BitVec_32 .SCR) h
  simp only [Footprint.restore, CycleAmbient, List.foldl_cons, List.foldl_nil, Loc.copy, RegMap.set] at hhcr hscr
  refine ⟨?_, ?_, mair_congr (restore_cycleAmbient_eq h).2.2.1 hm1 hm2 hm3 hk.mair,
    EL0E0pd1.congr (restore_cycleAmbient_eq h).2.2.1 hscr3 hhcr ht1 ht2 hscr hk.e0pd1⟩
  · intro a ha
    have hold := hk.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [Atom.holds, hed', hedesr, hedeccr, hedecr, hoseccr, hmdscr, hpmbl, hpm1, hpm2, hbr1, hbr2, hspe] using hold
  · rcases hk.edscrNonDebug with h1 | h2
    · exact Or.inl (by simpa [Atom.holds, hed'] using h1)
    · exact Or.inr (by simpa [Atom.holds, hed'] using h2)

theorem censusReady_of_fields {r1 r2 : Regs}
    (hf : r2.FeatureImpl = r1.FeatureImpl)
    (hi : r2.bank_Int = r1.bank_Int)
    (hdcz : r2.bank_BitVec_64 .DCZID_EL0 = r1.bank_BitVec_64 .DCZID_EL0)
    (hbrb : r2.bank_BitVec_64 .BRBIDR0_EL1 = r1.bank_BitVec_64 .BRBIDR0_EL1)
    (hgp : r2.bank_BitVec_64 .GPCCR_EL3 = r1.bank_BitVec_64 .GPCCR_EL3)
    (hm1 : r2.bank_BitVec_64 .MAIR_EL1 = r1.bank_BitVec_64 .MAIR_EL1)
    (hm2 : r2.bank_BitVec_64 .MAIR_EL2 = r1.bank_BitVec_64 .MAIR_EL2)
    (hm3 : r2.bank_BitVec_64 .MAIR_EL3 = r1.bank_BitVec_64 .MAIR_EL3)
    (_ht1 : r2.bank_BitVec_64 .TCR_EL1 = r1.bank_BitVec_64 .TCR_EL1)
    (_ht2 : r2.bank_BitVec_64 .TCR_EL2 = r1.bank_BitVec_64 .TCR_EL2)
    (_ht3 : r2.bank_BitVec_64 .TCR_EL3 = r1.bank_BitVec_64 .TCR_EL3)
    (_hvt : r2.bank_BitVec_64 .VTCR_EL2 = r1.bank_BitVec_64 .VTCR_EL2)
    (_ht21 : r2.bank_BitVec_64 .TCR2_EL1 = r1.bank_BitVec_64 .TCR2_EL1)
    (_ht22 : r2.bank_BitVec_64 .TCR2_EL2 = r1.bank_BitVec_64 .TCR2_EL2)
    (_hscr : r2.bank_BitVec_64 .SCR_EL3 = r1.bank_BitVec_64 .SCR_EL3)
    (hc : CensusReady r1) : CensusReady r2 := by
  have hfeat : ∀ f, featureAt r2 f = featureAt r1 f := fun f => by simp [featureAt, hf]
  have hlim : debugCountLimit r2 = debugCountLimit r1 := by simp [debugCountLimit, hfeat]
  have hbp : r2.bank_Int .NUM_BREAKPOINTS = r1.bank_Int .NUM_BREAKPOINTS := congrFun hi .NUM_BREAKPOINTS
  have hwp : r2.bank_Int .NUM_WATCHPOINTS = r1.bank_Int .NUM_WATCHPOINTS := congrFun hi .NUM_WATCHPOINTS
  have hctx : r2.bank_Int .__num_ctx_breakpoints = r1.bank_Int .__num_ctx_breakpoints := congrFun hi .__num_ctx_breakpoints
  have hpmu : r2.bank_Int .NUM_PMU_COUNTERS = r1.bank_Int .NUM_PMU_COUNTERS := congrFun hi .NUM_PMU_COUNTERS
  have hpa : r2.bank_Int .__supported_pa_size = r1.bank_Int .__supported_pa_size := congrFun hi .__supported_pa_size
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdr := hc.debugResources
    unfold DebugResourcesWellFormed at hdr ⊢
    simp only [Register.NUM_BREAKPOINTS, Register.NUM_WATCHPOINTS,
      Register.__num_ctx_breakpoints, Regs.ref_Int, hbp, hwp, hctx, hlim]
    exact hdr
  · simpa [PmuCountersWellFormed, Register.NUM_PMU_COUNTERS, Regs.ref_Int, hpmu] using hc.pmuCounters
  · simpa [PAMaxWellFormed, Register.__supported_pa_size, Regs.ref_Int, hpa] using hc.paMax
  · simpa [ZeroBlockWellFormed, Register.DCZID_EL0, Regs.ref_BitVec_64, hdcz, hfeat] using hc.zeroBlock
  · simpa [BrbeRecordsWellFormed, Register.BRBIDR0_EL1, Regs.ref_BitVec_64, hbrb, hfeat] using hc.brbeRecords
  · simpa [RmeDependencies, hfeat] using hc.rmeDependencies
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Res0WalkWellFormed, Register.TCR_EL1, Register.TCR_EL2, Register.TCR_EL3,
        Register.VTCR_EL2, Register.TCR2_EL1, Register.TCR2_EL2, Regs.ref_BitVec_64,
        _ht1, _ht2, _ht3, _hvt, _ht21, _ht22, hfeat] using hc.encoding.res0Walk
    · intro i hi8
      have hmi := hc.encoding.mairEncodings i hi8
      simpa [MairByteOk, Register.MAIR_EL1, Register.MAIR_EL2, Register.MAIR_EL3,
        Regs.ref_BitVec_64, hm1, hm2, hm3, hfeat] using hmi
    · simpa [GptConfigWellFormed, Register.GPCCR_EL3, Regs.ref_BitVec_64, hgp, hfeat] using hc.encoding.gptConfig
    · simpa [RealmEL2, Register.SCR_EL3, Regs.ref_BitVec_64, _hscr, hfeat] using hc.encoding.realmEL2

theorem implParams_of_fields {r1 r2 : Regs}
    (hf : r2.FeatureImpl = r1.FeatureImpl) (hi : r2.bank_Int = r1.bank_Int)
    (h : ImplementationParametersWellFormed r1) : ImplementationParametersWellFormed r2 := by
  have hfeat : ∀ f, featureAt r2 f = featureAt r1 f := fun f => by simp [featureAt, hf]
  have hsve : r2.bank_Int .__max_implemented_sveveclen = r1.bank_Int .__max_implemented_sveveclen :=
    congrFun hi .__max_implemented_sveveclen
  have hsme : r2.bank_Int .__max_implemented_smeveclen = r1.bank_Int .__max_implemented_smeveclen :=
    congrFun hi .__max_implemented_smeveclen
  simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
    Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
    Regs.ref_Int, hsve, hsme, hfeat] using h

/-- Shared prefix chain: `s → s0 → s1 → sPref → sAddr`, preserving readiness, scope,
`Cfg`, `fetchWord?`, `cfgAt`, `memOf`, and all architectural control registers. -/
theorem prefix_chain (s : State)
    (hready : UserReadyCycle s) (hbtt : BttNotReset s.regs) (hscope : FetchScope s)
    (hnoInt : ∃ req s0 s1, cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1) :
    ∃ (req : InterruptReq) (drawn : __InstrEnc × BitVec 32) (s0 s1 sPref sAddr : State),
      cycleDraws s = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 ∧
      userPrefix s1 = .ok drawn sPref ∧
      userFetchAddr sPref = .ok sAddr.regs._PC sAddr ∧
      StepReady sAddr ∧
      FetchScope sAddr ∧
      UserReadyCycle sAddr ∧
      sAddr.regs._PC = s.regs._PC ∧
      sAddr.regs.PSTATE = s.regs.PSTATE ∧
      sAddr.regs.FeatureImpl = s.regs.FeatureImpl ∧
      sAddr.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 ∧
      Register.ShouldAdvanceIT.get sAddr.regs = false ∧
      Register.ShouldAdvanceSS.get sAddr.regs = true ∧
      sAddr.mem = s.mem ∧
      (∀ va, cfgAt sAddr va = cfgAt s va) ∧
      (∀ va, fetchWord? sAddr va = fetchWord? s va) := by
  obtain ⟨req, s0, s1, hdraws, hpend⟩ := hnoInt
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst s0
  have hStep0 : StepReady s := userReadyCycle_to_stepReady hready hbtt
  have hSame1 : Exception.Drive.Same s s1 := takePending_false_same hStep0.user.aarch64 hpend
  obtain ⟨hStep1, hScope1⟩ := takePending_false_ready hStep0 hscope hpend
  obtain ⟨drawn, sPref, hPref⟩ := userPrefix_ok s1 hStep1.off hStep1.cycle.edesrZero
  obtain ⟨hStepPref, hScopePref⟩ := userPrefix_ready hStep1 hScope1 hPref
  have hsPrefEq : sPref = W pipeRegister () s1 := CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddrRun : userFetchAddr sPref = .ok sPref.regs._PC
      { sPref with regs := { sPref.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    userFetchAddr_run sPref hStepPref.user.aarch64
  let sAddr := { sPref with regs := { sPref.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } }
  have hsAddrW : sAddr = W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false sPref) := rfl
  obtain ⟨hStepAddr, hScopeAddr⟩ := userFetchAddr_ready hStepPref hScopePref hAddrRun
  have hRegs1 : s1.regs = s.regs := hSame1.1
  have hMem1 : s1.mem = s.mem := hSame1.2.1
  have hKernel1 : KernelMaintainedCfg s1.regs := hRegs1.symm ▸ hready.cfg.software
  have hKernelPref : KernelMaintainedCfg sPref.regs := by
    rw [hsPrefEq]; exact kernelCfg_pipe s1.regs hKernel1
  have hKernelAddr : KernelMaintainedCfg sAddr.regs := by
    refine ⟨fun a ha => ?_, hKernelPref.edscrNonDebug, hKernelPref.mair, hKernelPref.e0pd1⟩
    have hold := hKernelPref.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hold
  have hCensus1 : CensusReady s1.regs := hRegs1.symm ▸ hready.census
  have hCensusPref : CensusReady sPref.regs := by
    rw [hsPrefEq]
    exact censusReady_of_fields (r1 := s1.regs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCensus1
  have hImpl1 : ImplementationParametersWellFormed s1.regs := hRegs1.symm ▸ hready.implementationParameters
  have hImplPref : ImplementationParametersWellFormed sPref.regs := by
    rw [hsPrefEq]; exact implParams_of_fields rfl rfl hImpl1
  have hSee1 : Register.SEE.get s1.regs < 0 := hRegs1.symm ▸ hready.seeClean
  have hNoTx1 : featureAt s1.regs .FEAT_TME = false ∨ s1.regs.TSTATE.depth = 0 := hRegs1.symm ▸ hready.noTx
  have hCatch1 : Exception.CatchQuiet s1 := by unfold Exception.CatchQuiet; rw [hRegs1]; exact hready.cfg.catchQuiet
  have hUserReadyAddr : UserReadyCycle sAddr := {
    el0 := hStepAddr.user.el0
    aarch64 := hStepAddr.user.aarch64
    aa64el0 := hStepAddr.user.aa64el0
    noAArch32Above := hStepAddr.user.noAArch32Above
    implementationParameters := implParams_of_fields rfl rfl hImplPref
    securityEncoding := hStepAddr.user.securityEncoding
    census := censusReady_of_fields (r1 := sPref.regs) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hCensusPref
    seeClean := by
      change Register.SEE.get sPref.regs < 0
      rw [hsPrefEq]; exact hSee1
    noTx := by
      change featureAt sPref.regs .FEAT_TME = false ∨ sPref.regs.TSTATE.depth = 0
      rw [hsPrefEq]; exact hNoTx1
    cfg := {
      software := hKernelAddr
      debugOff := hStepAddr.off
      catchQuiet := by
        unfold Exception.CatchQuiet
        change (sPref.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
        rw [hsPrefEq]; exact hCatch1
      cycleReady := hStepAddr.cycle
    }
  }
  refine ⟨req, drawn, s, s1, sPref, sAddr, hdraws, hpend, hPref, hAddrRun,
    hStepAddr, hScopeAddr, hUserReadyAddr, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change sPref.regs._PC = s.regs._PC; rw [hsPrefEq]; exact show s1.regs._PC = s.regs._PC from congrArg Regs._PC hRegs1
  · change sPref.regs.PSTATE = s.regs.PSTATE; rw [hsPrefEq]; exact show s1.regs.PSTATE = s.regs.PSTATE from congrArg Regs.PSTATE hRegs1
  · change sPref.regs.FeatureImpl = s.regs.FeatureImpl; rw [hsPrefEq]; exact show s1.regs.FeatureImpl = s.regs.FeatureImpl from congrArg Regs.FeatureImpl hRegs1
  · change sPref.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3
    rw [hsPrefEq]; exact show s1.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 from congrArg (fun r => r.bank_BitVec_64 .SCR_EL3) hRegs1
  · change sPref.mem = s.mem; rw [hsPrefEq]; exact hMem1
  · intro va
    rw [hsAddrW, cfgAt_AdvanceSS, cfgAt_AdvanceIT, hsPrefEq, CyclePrefix.cfgAt_Pipe]
    exact cfgAt_regs_only s s1 va hRegs1
  · intro va
    rw [hsAddrW, fetchWord_AdvanceSS, fetchWord_AdvanceIT, hsPrefEq, fetchWord_Pipe]
    exact fetchWord_same hSame1 va

theorem userMid_chain (sFetch : State) (w : BitVec 32)
    (hStep : StepReady sFetch) (hReady : UserReadyCycle sFetch)
    (hIT : Register.ShouldAdvanceIT.get sFetch.regs = false)
    (hSS : Register.ShouldAdvanceSS.get sFetch.regs = true) :
    ∃ sMidPre : State,
      userMid .__A64 w sFetch = .ok () sMidPre ∧
      StepReady sMidPre ∧
      UserReadyCycle sMidPre ∧
      sMidPre.regs._PC = sFetch.regs._PC ∧
      sMidPre.regs.PSTATE = sFetch.regs.PSTATE ∧
      sMidPre.regs.FeatureImpl = sFetch.regs.FeatureImpl ∧
      sMidPre.regs.bank_BitVec_64 .SCR_EL3 = sFetch.regs.bank_BitVec_64 .SCR_EL3 ∧
      Register.__ThisInstrEnc.get sMidPre.regs = .__A64 ∧
      Register.__BranchTaken.get sMidPre.regs = false ∧
      Register.ShouldAdvanceIT.get sMidPre.regs = false ∧
      Register.ShouldAdvanceSS.get sMidPre.regs = true := by
  have emulator : __CheckForEmulatorTermination .__A64 w sFetch = .ok () sFetch := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) sFetch =
        .ok none sFetch := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get sFetch.regs) sFetch = _
      rw [show Register.__emulator_termination_opcode.get sFetch.regs = none from hStep.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, hPmu, hMemA, hTagsA, hEvA, _, hRestA⟩ :=
    Debug.Off.pmu_quiet sFetch hStep.off hStep.user PMU_EVENT_INST_SPEC
  have hDbgA := success_projection CycleExecuteFrames.readinessDebug _
    (pmu_readinessDebug PMU_EVENT_INST_SPEC) sFetch a () hPmu
  have hStepA := stepReady_of_quiet hStep hMemA hTagsA hEvA hRestA hDbgA
  obtain ⟨hPA, hPcA, hFA, hTsA, _, _, _, _, hItA, hSsA, hSeeA, _, _, _, hOsA, _, _, _, _, _, _, hScrA, _⟩ :=
    restore_cycleAmbient_eq hRestA
  obtain ⟨hIntA, hDczA, hBrbA, hGpA, hM1A, hM2A, hM3A, hT1A, hT2A, hT3A, hVtA, hT21A, hT22A, _⟩ :=
    restore_cycleAmbient_census hRestA
  have hKerA : KernelMaintainedCfg a.regs := kernelCfg_of_cycleAmbient hRestA (congrArg Prod.fst hDbgA) hReady.cfg.software
  let aFlags : State := { a with
    regs := Register.__ExclusiveMonitorSet.set false (Register.__BranchTaken.set false a.regs) }
  have hStepFlags : StepReady aFlags := by
    have heq : W bookkeepingReg aFlags.regs a = aFlags := by
      simp [W, bookkeepingReg, aFlags, Register.__ExclusiveMonitorSet, Register.__BranchTaken,
        Regs.ref_Bool, UserView.LocAlg.regmap_set_self]
      all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
    rw [← heq]; exact stepReady_bookkeeping _ _ hStepA
  obtain ⟨cond, b, hCond, hRegsB, hMemB, hTagsB, hEvB⟩ :
      ∃ c b, __DefaultCond .__A64 aFlags = .ok c b ∧
        b.regs = aFlags.regs ∧ b.mem = aFlags.mem ∧ b.tags = aFlags.tags ∧ b.events = aFlags.events := by
    obtain ⟨c, hc⟩ := CycleExecuteFrames.defaultCondition aFlags .__A64
    exact ⟨c, _, hc, rfl, rfl, rfl, rfl⟩
  have hStepB : StepReady b := stepReady_of_same ⟨hRegsB, hMemB, hTagsB, hEvB⟩ hStepFlags
  let bRec : State := { b with
    regs := Register.__currentCond.set cond (Register.__ThisInstr.set w (Register.__ThisInstrEnc.set .__A64 b.regs)) }
  have hStepRec : StepReady bRec := by
    have heq : W bookkeepingReg bRec.regs b = bRec := by
      simp [W, bookkeepingReg, bRec, Register.__currentCond, Register.__ThisInstr,
        Register.__ThisInstrEnc, Regs.ref_BitVec_4, Regs.ref_BitVec_32, UserView.LocAlg.regmap_set_self]
      all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
    rw [← heq]; exact stepReady_bookkeeping _ _ hStepB
  obtain ⟨sMidPre, hSpe, hMemM, hTagsM, hEvM, _, hRestM⟩ := Debug.Off.spePre_quiet bRec hStepRec.off
  have hDbgM := success_projection CycleExecuteFrames.readinessDebug _
    (spePre_readinessDebug ()) bRec sMidPre () hSpe
  have hStepM := stepReady_of_quiet hStepRec hMemM hTagsM hEvM hRestM hDbgM
  obtain ⟨hPM, hPcM, hFM, hTsM, _, _, hEncM, hBtM, hItM, hSsM, hSeeM, _, _, _, hOsM, _, _, _, _, _, _, hScrM, _⟩ :=
    restore_cycleAmbient_eq hRestM
  obtain ⟨hIntM, hDczM, hBrbM, hGpM, hM1M, hM2M, hM3M, hT1M, hT2M, hT3M, hVtM, hT21M, hT22M, _⟩ :=
    restore_cycleAmbient_census hRestM
  have hKerRec : KernelMaintainedCfg bRec.regs := by
    have hEqB : bRec.regs.bank_BitVec_32 ._EDSCR = a.regs.bank_BitVec_32 ._EDSCR := by
      change (b.regs.bank_BitVec_32.set .__ThisInstr w) ._EDSCR = _; simp [RegMap.set, hRegsB, aFlags]
    have hEqEdesr : bRec.regs.bank_BitVec_32 .EDESR = a.regs.bank_BitVec_32 .EDESR := by
      change (b.regs.bank_BitVec_32.set .__ThisInstr w) .EDESR = _; simp [RegMap.set, hRegsB, aFlags]
    have hEqEdeccr : bRec.regs.bank_BitVec_32 ._EDECCR = a.regs.bank_BitVec_32 ._EDECCR := by
      change (b.regs.bank_BitVec_32.set .__ThisInstr w) ._EDECCR = _; simp [RegMap.set, hRegsB, aFlags]
    have hEqEdecr : bRec.regs.bank_BitVec_32 .EDECR = a.regs.bank_BitVec_32 .EDECR := by
      change (b.regs.bank_BitVec_32.set .__ThisInstr w) .EDECR = _; simp [RegMap.set, hRegsB, aFlags]
    have hEq64 : bRec.regs.bank_BitVec_64 = a.regs.bank_BitVec_64 := by
      change b.regs.bank_BitVec_64 = _; rw [hRegsB]; rfl
    have hEqSpe : bRec.regs.bank_Bool .SPESampleInFlight = a.regs.bank_Bool .SPESampleInFlight := by
      change b.regs.bank_Bool .SPESampleInFlight = _; rw [hRegsB]; simp [aFlags, Register.__ExclusiveMonitorSet, Regs.ref_Bool, RegMap.set]
    have hFeq : bRec.regs.FeatureImpl = a.regs.FeatureImpl := by change b.regs.FeatureImpl = _; rw [hRegsB]; rfl
    have hEqScr : bRec.regs.bank_BitVec_32 .SCR = a.regs.bank_BitVec_32 .SCR := by
      change (b.regs.bank_BitVec_32.set .__ThisInstr w) .SCR = _; simp [RegMap.set, hRegsB, aFlags]
    refine ⟨?_, ?_, mair_congr hFeq (by rw [hEq64]) (by rw [hEq64]) (by rw [hEq64]) hKerA.mair,
      EL0E0pd1.congr64 hFeq hEq64 hEqScr hKerA.e0pd1⟩
    · intro at' hat
      have hold := hKerA.atoms at' hat
      simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at hat
      rcases hat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [Atom.holds, hEqB, hEqEdesr, hEqEdeccr, hEqEdecr, hEq64, hEqSpe] using hold
    · rcases hKerA.edscrNonDebug with h1 | h2
      · exact Or.inl (by simpa [Atom.holds, hEqB] using h1)
      · exact Or.inr (by simpa [Atom.holds, hEqB] using h2)
  have hKerM : KernelMaintainedCfg sMidPre.regs :=
    kernelCfg_of_cycleAmbient hRestM (congrArg Prod.fst hDbgM) hKerRec
  have hFRec : bRec.regs.FeatureImpl = a.regs.FeatureImpl := by change b.regs.FeatureImpl = _; rw [hRegsB]; rfl
  have hIntRec : bRec.regs.bank_Int = a.regs.bank_Int := by change b.regs.bank_Int = _; rw [hRegsB]; rfl
  have h64Rec : bRec.regs.bank_BitVec_64 = a.regs.bank_BitVec_64 := by change b.regs.bank_BitVec_64 = _; rw [hRegsB]; rfl
  have hTsRec : bRec.regs.TSTATE = a.regs.TSTATE := by change b.regs.TSTATE = _; rw [hRegsB]; rfl
  have hPRec : bRec.regs.PSTATE = a.regs.PSTATE := by change b.regs.PSTATE = _; rw [hRegsB]; rfl
  have hPcRec : bRec.regs._PC = a.regs._PC := by change b.regs._PC = _; rw [hRegsB]; rfl
  have hItRec : bRec.regs.ShouldAdvanceIT = a.regs.ShouldAdvanceIT := by change b.regs.ShouldAdvanceIT = _; rw [hRegsB]; rfl
  have hSsRec : bRec.regs.ShouldAdvanceSS = a.regs.ShouldAdvanceSS := by change b.regs.ShouldAdvanceSS = _; rw [hRegsB]; rfl
  have hBtRec : bRec.regs.__BranchTaken = false := by change b.regs.__BranchTaken = false; rw [hRegsB]; rfl
  have hUserReadyM : UserReadyCycle sMidPre := {
    el0 := hStepM.user.el0
    aarch64 := hStepM.user.aarch64
    aa64el0 := hStepM.user.aa64el0
    noAArch32Above := hStepM.user.noAArch32Above
    implementationParameters := implParams_of_fields (hFM.trans (hFRec.trans hFA)) (hIntM.trans (hIntRec.trans hIntA)) hReady.implementationParameters
    securityEncoding := hStepM.user.securityEncoding
    census := censusReady_of_fields (hFM.trans (hFRec.trans hFA)) (hIntM.trans (hIntRec.trans hIntA))
      (hDczM.trans (by rw [h64Rec]; exact hDczA))
      (hBrbM.trans (by rw [h64Rec]; exact hBrbA))
      (hGpM.trans (by rw [h64Rec]; exact hGpA))
      (hM1M.trans (by rw [h64Rec]; exact hM1A))
      (hM2M.trans (by rw [h64Rec]; exact hM2A))
      (hM3M.trans (by rw [h64Rec]; exact hM3A))
      (hT1M.trans (by rw [h64Rec]; exact hT1A))
      (hT2M.trans (by rw [h64Rec]; exact hT2A))
      (hT3M.trans (by rw [h64Rec]; exact hT3A))
      (hVtM.trans (by rw [h64Rec]; exact hVtA))
      (hT21M.trans (by rw [h64Rec]; exact hT21A))
      (hT22M.trans (by rw [h64Rec]; exact hT22A))
      (hScrM.trans (by rw [h64Rec]; exact hScrA))
      hReady.census
    seeClean := by
      change sMidPre.regs.bank_Int .SEE < 0
      rw [hSeeM, hIntRec, hSeeA]; exact hReady.seeClean
    noTx := by
      have hf : featureAt sMidPre.regs .FEAT_TME = featureAt sFetch.regs .FEAT_TME := by
        simp [featureAt, hFM, hFRec, hFA]
      have ht : sMidPre.regs.TSTATE.depth = sFetch.regs.TSTATE.depth := by
        rw [hTsM, hTsRec, hTsA]
      rw [hf, ht]; exact hReady.noTx
    cfg := {
      software := hKerM
      debugOff := hStepM.off
      catchQuiet := by
        unfold Exception.CatchQuiet
        rw [hOsM, h64Rec, hOsA]; exact hReady.cfg.catchQuiet
      cycleReady := hStepM.cycle
    }
  }
  have hMidRun : userMid .__A64 w sFetch = .ok () sMidPre := by
    unfold userMid
    simp only [bind, EStateM.bind, emulator, hPmu]
    change ((__DefaultCond .__A64 >>= fun c =>
      __SetThisInstrDetails .__A64 w c >>= fun _ => SPEPreExecution ()) aFlags) = _
    simp only [bind, EStateM.bind, hCond]
    have hDet : __SetThisInstrDetails .__A64 w cond b = .ok () bRec := rfl
    rw [hDet]
    exact hSpe
  exact ⟨sMidPre, hMidRun, hStepM, hUserReadyM,
    hPcM.trans (hPcRec.trans hPcA),
    hPM.trans (hPRec.trans hPA),
    hFM.trans (hFRec.trans hFA),
    hScrM.trans (by rw [h64Rec]; exact hScrA),
    hEncM,
    hBtM.trans hBtRec,
    hItM.trans (hItRec.trans (hItA.trans hIT)),
    hSsM.trans (hSsRec.trans (hSsA.trans hSS))⟩

private theorem add_decodeExecute_chain {real : Type} [SailReal real]
    (x : Forms.AddSubImm.Fields) (sMidPre : State)
    (hStep : StepReady sMidPre) (hNs : NonSecureCycle sMidPre.regs)
    (hReady : UserReadyCycle sMidPre)
    (hNoBti : sMidPre.regs.PSTATE.BTYPE = 0#2) :
    ∃ (c : Case Forms.AddSubImm.Fields) (sMidPost : State),
      c ∈ Add.spec.cases ∧
      c.ctx.Holds sMidPre.regs ∧
      (__DecodeExecute (real := real) .__A64 (Add.encode x) : SailM Unit) sMidPre = .ok () sMidPost ∧
      (c.prog real x).run sMidPre = .ok () sMidPost ∧
      StepReady sMidPost ∧
      Cfg sMidPost ∧
      sMidPost.regs._PC = sMidPre.regs._PC ∧
      sMidPost.regs.PSTATE = sMidPre.regs.PSTATE ∧
      sMidPost.regs.FeatureImpl = sMidPre.regs.FeatureImpl ∧
      sMidPost.regs.bank_BitVec_64 .SCR_EL3 = sMidPre.regs.bank_BitVec_64 .SCR_EL3 ∧
      Register.__ThisInstrEnc.get sMidPost.regs = Register.__ThisInstrEnc.get sMidPre.regs ∧
      Register.__BranchTaken.get sMidPost.regs = Register.__BranchTaken.get sMidPre.regs ∧
      Register.ShouldAdvanceIT.get sMidPost.regs = Register.ShouldAdvanceIT.get sMidPre.regs ∧
      Register.ShouldAdvanceSS.get sMidPost.regs = Register.ShouldAdvanceSS.get sMidPre.regs := by
  have hUR : UserReady Add.form sMidPre := {
    el0 := hReady.el0
    aarch64 := hReady.aarch64
    aa64el0 := hReady.aa64el0
    seeLt := by
      have hsee : Register.SEE.get sMidPre.regs < 0 := hReady.seeClean
      have hidx : (Add.form.seeIndex : Int) = 18 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReady.noAArch32Above
    implementationParameters := hReady.implementationParameters
    securityEncoding := hReady.securityEncoding
    census := hReady.census
  }
  have hnotHalted : Halted () sMidPre = .ok false sMidPre := by
    obtain ⟨w, hw, _, _, hst⟩ := hStep.off.noHalt.edscr
    have hrun := Exception.halted_run sMidPre
    obtain ⟨u, hred, _⟩ := hw sMidPre ⟨rfl, rfl, rfl, rfl⟩
    have hweq : w = Exception.edscrB sMidPre.regs :=
      (EStateM.Result.ok.inj (hred.symm.trans (Exception.edscr_read_run sMidPre))).1
    subst hweq
    have hhb : Exception.haltedB sMidPre.regs = false := by
      unfold Exception.haltedB
      rcases hst with h1 | h1 <;> simp [h1]
    rwa [hhb] at hrun
  let sMidPost : State :=
    { BtiStep.bumpsState [3924, 3921, 3922, 3923] sMidPre with
      regs := writeResult false false x (Register.SEE.set 18 sMidPre.regs) }
  have hProgEq : (BtiStep.decodePrefix Add.form.seeIndex [3924] (execProg false false x)).run sMidPre =
      .ok () sMidPost := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, execProg,
      Prog.run_setRegs]
    rfl
  have hCase : ∃ c ∈ Add.spec.cases, c.ctx.Holds sMidPre.regs ∧ (c.prog real x).run sMidPre = .ok () sMidPost := by
    cases hbti : featureAt sMidPre.regs .FEAT_BTI
    · refine ⟨BtiStep.caseOff (execSpec false false) Add.form.seeIndex [3924],
        List.mem_cons_self, ?_, hProgEq⟩
      intro a ha
      simp only [BtiStep.caseOff, List.mem_singleton] at ha
      subst ha
      simp [Atom.holds, hbti]
    · refine ⟨BtiStep.caseOn (execSpec false false) Add.form.seeIndex [3924],
        List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
      · intro a ha
        simp only [BtiStep.caseOn, List.mem_singleton] at ha
        subst ha
        simp [Atom.holds, hbti]
      · simp only [BtiStep.caseOn, BtiStep.decodePrefix, BtiStep.bumps, List.foldr_cons, List.foldr_nil,
          Prog.run_setRegs, Prog.run_bump, Prog.run_test]
        have hbf : btiFault (bumpState 3924 { sMidPre with regs := Register.SEE.set Add.form.seeIndex sMidPre.regs }) = false := by
          simp [btiFault, bumpState, Register.SEE, Regs.ref_Int, hNoBti]
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, bumpState]
        rfl
  obtain ⟨c, hcMem, hcHolds, hcRun⟩ := hCase
  have hDecA64 : (__DecodeA64 (real := real) (BitVec.toNat sMidPre.regs._PC) (Add.encode x) : SailM Unit) sMidPre =
      .ok () sMidPost := by
    have hStepEq := Add.step c hcMem real x (BitVec.toNat sMidPre.regs._PC) sMidPre hUR hcHolds
    exact hStepEq.trans hcRun
  have hDecExec : (__DecodeExecute (real := real) .__A64 (Add.encode x) : SailM Unit) sMidPre =
      .ok () sMidPost := by
    unfold __DecodeExecute
    simp only [bind, EStateM.bind, hnotHalted, Bool.false_eq_true, ↓reduceIte,
      __TryDecodeExecute, ExecuteA64, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, PreSail.readReg_apply, Register._PC, hDecA64]
  -- Preserve StepReady via ScalarCycleReady (cycleExecReady_see + writeX64 / writeSP_EL0)
  have hStepPost : StepReady sMidPost := by
    have hExec0 : CycleExecReady sMidPre := (cycleExecReady_iff sMidPre).mpr ⟨hStep, hNs⟩
    have hExec1 : CycleExecReady { sMidPre with regs := Register.SEE.set 18 sMidPre.regs } :=
      cycleExecReady_see sMidPre 18 hExec0
    let s1 := { sMidPre with regs := Register.SEE.set 18 sMidPre.regs }
    let v := (result false false x s1.regs).1
    have hExec2 : CycleExecReady { s1 with regs := writeResult false false x s1.regs } := by
      unfold writeResult writeDst
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hd : x.Rd.toNat < 31
      · have hne : x.Rd.toNat ≠ 31 := by omega
        have hwx := cycleExecReady_writeX64 s1 hExec1 x.Rd v
        have hreg : Forms.AddSubShift.writeX64 x.Rd v s1.regs =
            { s1.regs with gpr := s1.regs.gpr.set x.Rd.toNat v hd } := by
          simp only [Forms.AddSubShift.writeX64, hne, ↓reduceIte]
          congr 1
          ext i hi
          simp [Vector.setIfInBounds, Vector.set, Array.setIfInBounds, hd]
        rw [hreg] at hwx
        simpa only [hd, ↓reduceDIte, v] using hwx
      · have hsp := cycleExecReady_writeSP_EL0 s1 v hExec1
        simpa only [hd, ↓reduceDIte, Register.SP_EL0, v] using hsp
    have hStep2 : StepReady { s1 with regs := writeResult false false x s1.regs } :=
      ((cycleExecReady_iff _).mp hExec2).1
    exact stepReady_of_same (s := { s1 with regs := writeResult false false x s1.regs }) (t := sMidPost)
      ⟨rfl, rfl, rfl, rfl⟩ hStep2
  have hPostRegsField : sMidPost.regs.bank_BitVec_32 = sMidPre.regs.bank_BitVec_32 ∧
      sMidPost.regs.bank_BitVec_64 = sMidPre.regs.bank_BitVec_64 ∧
      sMidPost.regs.bank_Bool = sMidPre.regs.bank_Bool ∧
      sMidPost.regs._PC = sMidPre.regs._PC ∧
      sMidPost.regs.PSTATE = sMidPre.regs.PSTATE ∧
      sMidPost.regs.FeatureImpl = sMidPre.regs.FeatureImpl ∧
      sMidPost.regs.__ThisInstrEnc = sMidPre.regs.__ThisInstrEnc ∧
      sMidPost.regs.__BranchTaken = sMidPre.regs.__BranchTaken ∧
      sMidPost.regs.ShouldAdvanceIT = sMidPre.regs.ShouldAdvanceIT ∧
      sMidPost.regs.ShouldAdvanceSS = sMidPre.regs.ShouldAdvanceSS := by
    simp only [sMidPost, writeResult, writeDst, Register.SEE, Regs.ref_Int]
    by_cases hd : x.Rd.toNat < 31 <;> simp [hd]
  obtain ⟨h32, h64, hBool, hPc, hPs, hFi, hEnc, hBt, hIt, hSs⟩ := hPostRegsField
  have hKerPost : KernelMaintainedCfg sMidPost.regs := by
    refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReady.cfg.software.mair,
      EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReady.cfg.software.e0pd1⟩
    · intro a ha
      have hold := hReady.cfg.software.atoms a ha
      simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [Atom.holds, h32, h64, hBool] using hold
    · rcases hReady.cfg.software.edscrNonDebug with h1 | h2
      · exact Or.inl (by simpa [Atom.holds, h32] using h1)
      · exact Or.inr (by simpa [Atom.holds, h32] using h2)
  have hCfgPost : Cfg sMidPost := {
    software := hKerPost
    debugOff := hStepPost.off
    catchQuiet := by unfold Exception.CatchQuiet; rw [h64]; exact hReady.cfg.catchQuiet
    cycleReady := hStepPost.cycle
  }
  exact ⟨c, sMidPost, hcMem, hcHolds, hDecExec, hcRun, hStepPost, hCfgPost,
    hPc, hPs, hFi, by rw [h64], hEnc, hBt, hIt, hSs⟩

private def isAddImm : Form → Bool
  | .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate» => true
  | _ => false

private theorem eq_addImm_of_isAddImm {f : Form} (h : isAddImm f = true) : f = addImmForm := by
  cases f <;> first | rfl | cases h

private theorem addImm_in_allForms : addImmForm ∈ allForms := by
  have h : allForms.any isAddImm = true := by decide
  obtain ⟨f, hmem, heq⟩ := List.any_eq_true.mp h
  exact eq_addImm_of_isAddImm heq ▸ hmem

private theorem addImm_see_unique (f : Form) (hf : f ∈ allForms)
    (hsee : (f.seeIndex == addImmForm.seeIndex) = true) : f = addImmForm := by
  have h : allForms.all (fun g => !(g.seeIndex == addImmForm.seeIndex) || isAddImm g) = true := by decide
  have hg := List.all_eq_true.mp h f hf
  simp only [hsee, Bool.not_true, Bool.false_or] at hg
  exact eq_addImm_of_isAddImm hg

public section

/-- **Pilot B (clean ADD-immediate through `__TopLevel ()`).**
Single-state hypotheses `PilotAddImmHyp s x` ONLY (zero universal state hypotheses).
Explicitly chains every intermediate state from `s` through `cycleDraws`, `TakePendingInterrupts`,
`userPrefix`, `userFetchAddr`, `__FetchInstr`, `classify`, `userMid`, `__DecodeExecute` (proved
from `Add.step` + `AddSubImm.Core.execProg`), `PMUEvent PMU_EVENT_INST_RETIRED`, and
`endOfInstruction` (`S5`), concluding `(__TopLevel ()) s = .ok () t`, `t.regs._PC = s.regs._PC + 4`,
and `t.regs.PSTATE.EL = 0#2`. -/
theorem pilot_addImm_topLevel_clean {real : Type} [SailReal real]
    (inv : InventoryWitnesses) (hinv : inv addImmForm = some Add.witness)
    (x : Forms.AddSubImm.Fields) (s : State) (h : PilotAddImmHyp s x) :
    ∃ (req : InterruptReq) (drawn : __InstrEnc × BitVec 32)
      (s0 s1 sPref sAddr sFetch sMidPre sMidPost sRet t : State)
      (d : DecodedForm inv) (c : Case Forms.AddSubImm.Fields),
      UserView.cycleDraws s = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 ∧
      UserView.userPrefix s1 = .ok drawn sPref ∧
      UserView.userFetchAddr sPref = .ok sAddr.regs._PC sAddr ∧
      sAddr.regs._PC = s.regs._PC ∧
      (__FetchInstr sAddr.regs._PC : SailM (__InstrEnc × BitVec 32)) sAddr = .ok (.__A64, Add.encode x) sFetch ∧
      classify inv (Add.encode x) = some d ∧ d.form = addImmForm ∧
      UserView.userMid .__A64 (Add.encode x) sFetch = .ok () sMidPre ∧
      c ∈ Add.spec.cases ∧ c.ctx.Holds sMidPre.regs ∧
      (__DecodeExecute (real := real) .__A64 (Add.encode x) : SailM Unit) sMidPre = .ok () sMidPost ∧
      (c.prog real x).run sMidPre = .ok () sMidPost ∧
      (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sMidPost = .ok () sRet ∧
      endOfInstruction sRet = .ok () t ∧
      EndOfInstructionPost sRet t ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.PSTATE.EL = 0#2 ∧
      EndOfInstructionPost sMidPost t := by
  have hStepInit : StepReady s := userReadyCycle_to_stepReady h.ready h.btt
  -- 1. Prefix chain: s → s0 → s1 → sPref → sAddr
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, hDraws, hPend, hPref, hAddr,
    hStepAddr, hScopeAddr, hReadyAddr, hPcAddr, hPsAddr, hFiAddr, hScrAddr,
    hItAddr, hSsAddr, _, _, hWordEq⟩ :=
    prefix_chain s h.ready h.btt h.scope h.noPendingInt
  -- Extract raw non-secure routing facts at sAddr (where ShouldAdvanceSS = true)
  have hNsAddr : NonSecureCycle sAddr.regs :=
    ((UserView.cycleExecReady_iff sAddr).mp (UserView.prefetch_to_exec
      ((UserView.cyclePreFetchReady_iff sAddr).mpr ⟨hStepAddr, hScopeAddr⟩))).2
  have hEndRouting : featureAt sAddr.regs .FEAT_RME = false ∧
      haveEL sAddr.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get sAddr.regs) = 1#1 := by
    have hEpi := (UserView.cycleEpilogueReady_iff sAddr).mp
      (UserView.exec_to_end ((UserView.cycleExecReady_iff sAddr).mpr ⟨hStepAddr, hNsAddr⟩))
    have hR := (UserView.cycleEndRouting_iff sAddr).mp (hEpi.2 hSsAddr)
    exact ⟨hR.1, hR.2.1, hR.2.2.1⟩
  -- 2. Mapped fetch: sAddr → sFetch
  have hWordAddr : fetchWord? sAddr sAddr.regs._PC = some (Add.encode x) := by
    rw [hWordEq, hPcAddr]; exact h.wordAtPC
  obtain ⟨sFetch, _, _, _, hFetch, _, _, hFetchRegs, _, _⟩ :=
    s4_fetchInstr_mapped sAddr hScopeAddr (Add.encode x) hWordAddr
  have hStepFetch : StepReady sFetch := by
    obtain ⟨t', hF', hSt', _⟩ :=
      CycleExecuteFrames.fetch_success_ready_config sAddr hStepAddr hScopeAddr (Add.encode x) hWordAddr
    have hteq : t' = sFetch := (EStateM.Result.ok.inj (hF'.symm.trans hFetch)).2
    exact hteq ▸ hSt'
  have hReadyFetch : UserReadyCycle sFetch := by
    have h32 : sFetch.regs.bank_BitVec_32 = sAddr.regs.bank_BitVec_32 := by rw [hFetchRegs]; rfl
    have h64 : sFetch.regs.bank_BitVec_64 = sAddr.regs.bank_BitVec_64 := by rw [hFetchRegs]; rfl
    have hInt : sFetch.regs.bank_Int = sAddr.regs.bank_Int := by rw [hFetchRegs]; rfl
    have hFi : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
    have hTs : sFetch.regs.TSTATE = sAddr.regs.TSTATE := by rw [hFetchRegs]; rfl
    have hSpe : sFetch.regs.bank_Bool .SPESampleInFlight = sAddr.regs.bank_Bool .SPESampleInFlight := by
      rw [hFetchRegs]; simp [fetchRegs, Register.InGuardedPage, Register.__InstructionStep,
        Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
    have hKerFetch : KernelMaintainedCfg sFetch.regs := by
      refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.cfg.software.mair,
        EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReadyAddr.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyAddr.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hSpe] using hold
      · rcases hReadyAddr.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    exact {
      el0 := hStepFetch.user.el0
      aarch64 := hStepFetch.user.aarch64
      aa64el0 := hStepFetch.user.aa64el0
      noAArch32Above := hStepFetch.user.noAArch32Above
      implementationParameters := implParams_of_fields hFi hInt hReadyAddr.implementationParameters
      securityEncoding := hStepFetch.user.securityEncoding
      census := censusReady_of_fields hFi hInt (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.census
      seeClean := by change sFetch.regs.bank_Int .SEE < 0; rw [hInt]; exact hReadyAddr.seeClean
      noTx := by
        have hf : featureAt sFetch.regs .FEAT_TME = featureAt sAddr.regs .FEAT_TME := by simp [featureAt, hFi]
        rw [hf, hTs]; exact hReadyAddr.noTx
      cfg := {
        software := hKerFetch
        debugOff := hStepFetch.off
        catchQuiet := by unfold Exception.CatchQuiet; rw [h64]; exact hReadyAddr.cfg.catchQuiet
        cycleReady := hStepFetch.cycle
      }
    }
  -- 3. Classify ADD-immediate word (S7)
  have hMask : Add.encode x &&& addImmForm.mask = addImmForm.value := Add.encode_mask x
  have hRes : ∀ c ∈ addImmForm.reserved, Add.encode x &&& c.1 ≠ c.2 := by
    intro c hc; change c ∈ ([] : List _) at hc; cases hc
  obtain ⟨d, hClass, hForm⟩ : ∃ d, classify inv (Add.encode x) = some d ∧ d.form = addImmForm := by
    have hMatchSelf : matchesForm addImmForm (Add.encode x) = true := by
      unfold matchesForm
      simp [hMask, show addImmForm.reserved = [] from rfl]
    have hUniq : ∀ f ∈ allForms, matchesForm f (Add.encode x) = true → f = addImmForm := by
      intro f hf hmf
      have hdisjOr := List.all_eq_true.mp addImm_disjoint_all f hf
      simp only [Bool.or_eq_true] at hdisjOr
      rcases hdisjOr with hsee | hdisj
      · exact addImm_see_unique f hf hsee
      · exact False.elim (formsDisjoint_sound hdisj (Add.encode x) ⟨hMatchSelf, hmf⟩)
    have hFind : classifyForm (Add.encode x) = some addImmForm := by
      unfold classifyForm
      cases hF : allForms.find? (fun f => matchesForm f (Add.encode x)) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hF addImmForm addImm_in_allForms
        rw [hMatchSelf] at hfalse
        exact hfalse rfl
      | some f =>
        have hmemf := List.mem_of_find?_eq_some hF
        have hpred := List.find?_some hF
        rw [hUniq f hmemf hpred]
    have hEqC : classify inv (Add.encode x) =
        some ⟨addImmForm, Add.witness, hinv, Classical.choose (Add.witness.spec.encode_onto (Add.encode x) hMask hRes)⟩ := by
      unfold classify
      rw [hFind]
      dsimp only
      split
      · rename_i hnone; rw [hinv] at hnone; cases hnone
      · rename_i W hW
        have hWeq : W = Add.witness := Option.some.inj (hW.symm.trans hinv)
        subst hWeq
        split
        · rfl
        · rename_i hneg; exact absurd (And.intro hMask hRes) hneg
    exact ⟨⟨addImmForm, Add.witness, hinv, Classical.choose (Add.witness.spec.encode_onto (Add.encode x) hMask hRes)⟩,
      hEqC, rfl⟩
  -- 4. userMid: sFetch → sMidPre
  have hItFetch : Register.ShouldAdvanceIT.get sFetch.regs = false := by rw [hFetchRegs]; exact hItAddr
  have hSsFetch : Register.ShouldAdvanceSS.get sFetch.regs = true := by rw [hFetchRegs]; exact hSsAddr
  obtain ⟨sMidPre, hMid, hStepMid, hReadyMid, hPcMid, hPsMid, hFiMid, hScrMid,
    hEncMid, hBtMid, hItMid, hSsMid⟩ :=
    userMid_chain sFetch (Add.encode x) hStepFetch hReadyFetch hItFetch hSsFetch
  have hPcFetch : sFetch.regs._PC = sAddr.regs._PC := by rw [hFetchRegs]; rfl
  have hPsFetch : sFetch.regs.PSTATE = sAddr.regs.PSTATE := by rw [hFetchRegs]; rfl
  have hFiFetch : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
  have hScrFetch : sFetch.regs.bank_BitVec_64 .SCR_EL3 = sAddr.regs.bank_BitVec_64 .SCR_EL3 := by rw [hFetchRegs]; rfl
  have hNoBtiMid : sMidPre.regs.PSTATE.BTYPE = 0#2 := by
    rw [hPsMid, hPsFetch, hPsAddr]; exact h.noBti
  have hNsMid : NonSecureCycle sMidPre.regs :=
    UserView.nonSecure_of_config (Prod.ext (hFiMid.trans hFiFetch) (hScrMid.trans hScrFetch)) hNsAddr
  -- 5. __DecodeExecute: sMidPre → sMidPost (PROVED from Add.step + AddSubImm.Core.execProg)
  obtain ⟨c, sMidPost, hcMem, hcHolds, hDecExec, hcRun, hStepPost, hCfgPost,
    hPcPost, hPsPost, hFiPost, hScrPost, hEncPost, hBtPost, hItPost, hSsPost⟩ :=
    add_decodeExecute_chain (real := real) x sMidPre hStepMid hNsMid hReadyMid hNoBtiMid
  -- 6. PMUEvent PMU_EVENT_INST_RETIRED: sMidPost → sRet
  obtain ⟨sRet, hPmuRet, hMemR, hTagsR, hEvR, hChR, hRestR⟩ :=
    Debug.Off.pmu_quiet sMidPost hStepPost.off hStepPost.user PMU_EVENT_INST_RETIRED
  have hDbgR := success_projection CycleExecuteFrames.readinessDebug _
    (pmu_readinessDebug PMU_EVENT_INST_RETIRED) sMidPost sRet () hPmuRet
  have hStepRet := stepReady_of_quiet hStepPost hMemR hTagsR hEvR hRestR hDbgR
  obtain ⟨hPR, hPcR, hFiR, _, _, _, hEncR, hBtR, hItR, hSsR, _, _, _, _, hOsR, _, _, _, _, _, _, hScrR, _⟩ :=
    restore_cycleAmbient_eq hRestR
  have hCfgRet : Cfg sRet := {
    software := kernelCfg_of_cycleAmbient hRestR (congrArg Prod.fst hDbgR) hCfgPost.software
    debugOff := hStepRet.off
    catchQuiet := by unfold Exception.CatchQuiet; rw [hOsR]; exact hCfgPost.catchQuiet
    cycleReady := hStepRet.cycle
  }
  have hFiEq : sRet.regs.FeatureImpl = sAddr.regs.FeatureImpl :=
    hFiR.trans (hFiPost.trans (hFiMid.trans hFiFetch))
  have hScrEq : sRet.regs.bank_BitVec_64 .SCR_EL3 = sAddr.regs.bank_BitVec_64 .SCR_EL3 :=
    hScrR.trans (hScrPost.trans (hScrMid.trans hScrFetch))
  -- 7. endOfInstruction (S5): sRet → t
  have hFeatRet : ∀ f, featureAt sRet.regs f = featureAt sAddr.regs f := fun f => by simp [featureAt, hFiEq]
  have hEoiSS : Register.ShouldAdvanceSS.get sRet.regs = true →
      featureAt sRet.regs .FEAT_RME = false ∧
      haveEL sRet.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get sRet.regs) = 1#1 ∧
      noAArch32Above sRet.regs ∧
      featureAt sRet.regs .FEAT_AA64EL0 = true := fun _ =>
    ⟨by rw [hFeatRet]; exact hEndRouting.1,
     by simpa [haveEL, hFeatRet] using hEndRouting.2.1,
     by simpa [Register.SCR_EL3, Regs.ref_BitVec_64, hScrEq] using hEndRouting.2.2,
     hStepRet.user.noAArch32Above,
     hStepRet.user.aa64el0⟩
  obtain ⟨t, hEoi, hEoiPost⟩ := s5_endOfInstruction_proved sRet hCfgRet
    hStepRet.user.el0
    (hEncR.trans (hEncPost.trans hEncMid))
    (hItR.trans (hItPost.trans hItMid))
    hEoiSS
  -- 8. Assemble __TopLevel () s = .ok () t via UserView.topLevel_userBody
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    have hEq := UserView.topLevel_userBody (real := real) UserView.cycleSplit UserView.userStep s hStepInit.off
    rw [hEq]
    have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
      have hSame1 := takePending_false_same hStepInit.user.aarch64 (cycleDraws_state hDraws ▸ hPend)
      rw [hSame1.1]; exact h.btt
    have hBttBeq : (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false := by
      cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
    have hBody : UserView.userBody (real := real) s1 = .ok () t := by
      unfold UserView.userBody
      simp only [bind, EStateM.bind, hPref, PreSail.sailTryCatch, sailTryCatch,
        EStateM.tryCatch, hAddr, hFetch, hMid, hDecExec, hPmuRet]
      change endOfInstruction sRet = .ok () t
      exact hEoi
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, hPend, Bool.not_false, ↓reduceIte,
      PreSail.readReg_apply, Register.Branchtypetaken, hBttBeq, Bool.false_eq_true, hBody]
  -- 9. Extract final PC = s.regs._PC + 4 and EL = 0#2 from EndOfInstructionPost
  have hPcRet : sRet.regs._PC = s.regs._PC :=
    hPcR.trans (hPcPost.trans (hPcMid.trans (hPcFetch.trans hPcAddr)))
  have hBtRet : Register.__BranchTaken.get sRet.regs = false :=
    hBtR.trans (hBtPost.trans hBtMid)
  have hPcFinal : t.regs._PC = s.regs._PC + 4#64 := by
    have hp := hEoiPost.pcAdvance
    simp only [hBtRet, Bool.false_eq_true, ↓reduceIte, hPcRet] at hp
    exact hp
  have hElFinal : t.regs.PSTATE.EL = 0#2 :=
    hEoiPost.elPreserved.trans hStepRet.user.el0
  -- 10. The PMU event is quiet on every field EndOfInstructionPost reads, so the post also holds from sMidPost.
  have hEoiMid : EndOfInstructionPost sMidPost t := by
    have hpc := congrArg Regs._PC hRestR
    have hbt := congrArg Regs.__BranchTaken hRestR
    have hti := congrArg (fun r : Regs => r.bank_BitVec_32 .__ThisInstr) hRestR
    have hbn := congrArg Regs.BTypeNext hRestR
    have hps := congrArg Regs.PSTATE hRestR
    simp only [Footprint.restore, CycleAmbient, List.foldl_cons, List.foldl_nil, Loc.copy, RegMap.set]
      at hpc hbt hti hbn hps
    have hbt' : Register.__BranchTaken.get sRet.regs = Register.__BranchTaken.get sMidPost.regs := hbt
    have hti' : Register.__ThisInstr.get sRet.regs = Register.__ThisInstr.get sMidPost.regs := hti
    have hbn' : Register.BTypeNext.get sRet.regs = Register.BTypeNext.get sMidPost.regs := hbn
    exact {
      pcAdvance := by have h := hEoiPost.pcAdvance; rw [hbt', hpc] at h; exact h
      btypeUpdate := fun hne => by
        have h := hEoiPost.btypeUpdate (by rw [hti']; exact hne); rw [hbn'] at h; exact h
      btypeNextZero := hEoiPost.btypeNextZero
      notGuarded := hEoiPost.notGuarded
      elPreserved := by rw [hEoiPost.elPreserved, hps]
      memPreserved := hEoiPost.memPreserved.trans hMemR
      tagsPreserved := hEoiPost.tagsPreserved.trans hTagsR
      choicePreserved := hEoiPost.choicePreserved.trans hChR
    }
  refine ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, sMidPost, sRet, t, d, c,
    hDraws, hPend, hPref, hAddr, hPcAddr, hFetch, hClass, hForm, hMid, hcMem, hcHolds,
    hDecExec, hcRun, hPmuRet, hEoi, hEoiPost, hTop, hPcFinal, hElFinal, hEoiMid⟩

/-- **Pilot B (faulting-fetch through `__TopLevel ()` prefix into restated unconditional `S4` + `S6`).**
Single-state hypotheses `PilotFetchFaultHyp s c` ONLY (zero universal state hypotheses; zero guarded
implications on existential states). Explicitly chains `s → s0 → s1 → sPref → sAddr`, then applies
restated `s4_fetchInstr_fault` to prove unconditionally that `__FetchInstr sAddr.regs._PC` raises
`Error_ExceptionTaken ()` at `t` with an instruction-abort receipt pinned to `evState.regs._PC = s.regs._PC`
(`ELR_el = s.regs._PC`) at `el ∈ {EL1, EL2}`. -/
theorem pilot_addImm_topLevel_fetchFault
    (s : State) (c : Translate.Cfg) (h : PilotFetchFaultHyp s c) :
    ∃ (req : InterruptReq) (drawn : __InstrEnc × BitVec 32)
      (s0 s1 sPref sAddr t evState : State)
      (el : BitVec 2) (rec : ExceptionRecord),
      UserView.cycleDraws s = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 ∧
      UserView.userPrefix s1 = .ok drawn sPref ∧
      UserView.userFetchAddr sPref = .ok sAddr.regs._PC sAddr ∧
      sAddr.regs._PC = s.regs._PC ∧
      (__FetchInstr sAddr.regs._PC : SailM (__InstrEnc × BitVec 32)) sAddr =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .instrAbort ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .instrAbort evState t := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, hDraws, hPend, hPref, hAddr,
    _, hScopeAddr, hReadyAddr, hPcAddr, _, hFiAddr, _, _, _, hMemAddr, hCfgEq, _⟩ :=
    prefix_chain s h.ready h.btt h.scope h.noPendingInt
  have hCfgAddr : cfgAt sAddr sAddr.regs._PC = some c := by
    rw [hCfgEq, hPcAddr]; exact h.cfg
  have hAllFaultsAddr : ∀ alt ∈ (translate c (memOf sAddr) fetchAccess sAddr.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
    have hm : memOf sAddr = memOf s := by unfold memOf; rw [hMemAddr]
    rw [hm, hPcAddr]; exact h.allFaults
  have hSyncAddr : UserView.CycleSynchronousEntryConfig sAddr.regs := by
    have hfeat : ∀ f, featureAt sAddr.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFiAddr]
    have hl := h.syncCfg.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hReadyAddr.implementationParameters⟩,
      by rw [hfeat]; exact h.syncCfg.2.1,
      by rw [hfeat]; exact h.syncCfg.2.2⟩
  obtain ⟨t, evState, el, rec, hFetch, hEvPC, hEvEL0, hel, hCls, hElT, hRec, hOut⟩ :=
    s4_fetchInstr_fault sAddr hReadyAddr hScopeAddr c hCfgAddr hAllFaultsAddr hSyncAddr
  rw [hPcAddr] at hEvPC hRec
  exact ⟨req, drawn, s0, s1, sPref, sAddr, t, evState, el, rec,
    hDraws, hPend, hPref, hAddr, hPcAddr, hFetch, hEvPC, hEvEL0, hel, hCls, hElT, hRec, hOut⟩


end

end IsaWitness.Std.Cycle.Proof
