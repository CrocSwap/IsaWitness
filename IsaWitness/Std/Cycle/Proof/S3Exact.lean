/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Exact.Defs
import all IsaWitness.Std.Cycle.Proof.S3Exact.Defs
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Agreement.Internal.ConcreteBranchAgreement
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.Proof.S3Narrow
import all IsaWitness.Std.Cycle.Proof.S3Narrow
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady

/-!
# S3 (c): exact register writes (prototype on ADD/SUB immediate)

The generated bundles certify `writes := userLocs ++ extras`, which includes `PSTATE.EL`, `_PC`, ELR/SPSR. For the
readiness frame of S3 (c) we need the exact footprint union, re-proved here with the bundles' own tactic.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open ArmFull.Register (SPESampleInFlight EDECR MDSCR_EL1)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem addImm_writesExact : ∀ c ∈ Forms.AddSubImm.Add.spec.cases, ∀ (real : Type) [SailReal real]
    (x : Forms.AddSubImm.Add.spec.Fields),
    (c.prog real x).Writes (gprLocs ++ [.field .SP_EL0, .bInt .SEE]) := by
  effects_cases
  all_goals
    rename_i l hl
    unfold Forms.AddSubImm.resultFootprint Forms.AddSubImm.dstFootprint at hl
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hl
    split at hl <;> simp_all [gprLocs, List.mem_finRange]

private theorem cycleExecReady_dataRestore (fp : Footprint) (s : State) (values : Regs)
    (phase : CycleExecReady s) (safeLoc : ∀ loc ∈ fp, DataLoc loc) :
    CycleExecReady {s with regs := fp.restore values s.regs} := by
  induction fp generalizing s with
  | nil => exact phase
  | cons loc rest restReady =>
    have safe := safeLoc loc (List.Mem.head _)
    have allowed : loc = .bInt .SEE ∨ (∃ d, loc = .gpr d) ∨ loc ∈ UserView.branchPhaseWrites := by
      rcases safe with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · subst h; exact Or.inr (Or.inr (by simp [UserView.branchPhaseWrites]))
    have btt : BttNotReset (loc.copy values s.regs) := by
      rcases safe with rfl | ⟨_, rfl⟩ | rfl <;> exact ((cycleExecReady_iff s).1 phase).1.btt
    have after := UserView.cycleExecReady_decoderData s values loc allowed phase btt
    exact restReady {s with regs := loc.copy values s.regs} after
      (fun l member => safeLoc l (List.Mem.tail loc member))

/-- **H-set for data footprints.** A register update framed by a footprint of data locations keeps
`CycleExecReady`. -/
theorem cycleExecReady_dataFrames (fp : Footprint) (s : State) (update : Regs → Regs)
    (phase : CycleExecReady s) (safeLoc : ∀ loc ∈ fp, DataLoc loc)
    (distinct : fp.Pairwise (fun l l' => LocAlg.overlap l l' = false)) (frame : fp.Frames update) :
    CycleExecReady {s with regs := update s.regs} := by
  have applied : fp.restore (update s.regs) s.regs = update s.regs := by
    calc
      _ = fp.restore (update s.regs) (fp.restore s.regs (update s.regs)) :=
        congrArg (fp.restore (update s.regs)) (frame s.regs).symm
      _ = _ := by rw [Exception.restore_restore _ distinct, Exception.restore_self]
  have preserved := cycleExecReady_dataRestore fp s (update s.regs) phase safeLoc
  rwa [applied] at preserved

/-- **Execution readiness is determined by its registers.** If `r` agrees with `s.regs` on `S3Narrow.branchReads` (the SPE/BRBE query reads, without PSTATE flags and the SPE sample
record) and on the
registers of `ReadyRegsEq`, and keeps `Branchtypetaken` off RESET, readiness carries over. -/
private theorem cycleExecReady_of_regs (s : State) (r : Regs) (phase : CycleExecReady s)
    (agree : Agree S3Narrow.branchReads s.regs r) (eqs : ReadyRegsEq s.regs r) (nonReset : BttNotReset r) :
    CycleExecReady {s with regs := r} := by
  let t : State := {s with regs := r}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    UserView.flagQueryAnswers
      (actionRequires_run (S3Narrow.statisticalProfilingQuery ()) (fun _ hl => hl))
      (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) agree h.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) t false :=
    UserView.flagQueryAnswers (actionRequires_run (S3Narrow.branchRecordAllowedQuery _) (fun _ hl => hl))
      (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) agree h.off.brbeOff
  obtain ⟨u', raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
      simp only [IsaWitness.Std.Exception.edscrB, t, eqs.edscr, eqs.mdccsr]
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := eqs.oseccr
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  have fe : ∀ f, featureAt r f = featureAt s.regs f := featureAt_congr eqs.feat
  have brbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [show t.regs.PSTATE.EL = s.regs.PSTATE.EL from eqs.el]; exact brbe
  apply (cycleExecReady_iff t).2
  refine ⟨⟨⟨?_, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, ?_⟩, spe, ?_, brbeT⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, nonReset⟩, ?_⟩
  · show _get_MDSCR_EL1_Type_SS ((MDSCR_EL1).get r) = 0#1 ∧ _get_MDSCR_EL1_Type_MDE ((MDSCR_EL1).get r) = 0#1
    rw [eqs.mdscr]; exact h.off.mdscr
  · show _get_EDECR_Type_RCE ((EDECR).get r) = 0#1 ∧ _get_EDECR_Type_OSUCE ((EDECR).get r) = 0#1 ∧
      _get_EDECR_Type_SS ((EDECR).get r) = 0#1 ∧ _get_EDECR_Type_PME ((EDECR).get r) = 0#1
    rw [eqs.edecr]; exact h.off.noHalt.edecr
  · show (SPESampleInFlight).get r = false
    rw [eqs.spe]; exact h.off.speIdle
  · show r.PSTATE.EL = 0#2
    rw [eqs.el]; exact h.user.el0
  · show r.PSTATE.nRW = 0#1
    rw [eqs.nrw]; exact h.user.aarch64
  · show featureAt r .FEAT_AA32EL1 = false ∧ featureAt r .FEAT_AA32EL2 = false ∧ featureAt r .FEAT_AA32EL3 = false
    rw [fe, fe, fe]; exact h.user.noAArch32Above
  · show SecurityEncodingValid r
    have hs := h.user.securityEncoding
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hs ⊢
    simp only [fe, eqs.scr]
    exact hs
  · show featureAt r .FEAT_AA64EL0 = true
    rw [fe]; exact h.user.aa64el0
  · show PmuCountersWellFormed r
    unfold PmuCountersWellFormed; rw [eqs.pmu]; exact h.user.pmuCounters
  · show EmulatorTerminationOff r
    unfold EmulatorTerminationOff; rw [eqs.emu]; exact h.cycle.emulatorOff
  · show EdesrZero r
    unfold EdesrZero; rw [eqs.edesr]; exact h.cycle.edesrZero
  · show NonSecureCycle r
    unfold NonSecureCycle Regime.haveEL at *
    simpa only [fe, eqs.scr] using security

private theorem agreeAt_get {l : Loc} {a b : Regs} (h : LocAlg.AgreeAt l a b) : l.copy a b = b := h

/-- **H-set (value-aware).** A framed register update that overlaps no readiness read other than `Branchtypetaken`,
and leaves `Branchtypetaken` off RESET, keeps `CycleExecReady`. -/
theorem cycleExecReady_frames_value (fp : Footprint) (g : Regs → Regs) (fr : fp.Frames g) (s : State)
    (hd : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false)
    (hbtt : BttNotReset (g s.regs)) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := g s.regs} := by
  have hkeep : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, LocAlg.AgreeAt k s.regs (g s.regs) := fun k hk =>
    LocAlg.agreeAt_symm (LocAlg.frames_unchanged fr (hd k hk) s.regs)
  have agree : Agree S3Narrow.branchReads s.regs (g s.regs) := fun k hk => hkeep k (List.mem_append_left _ hk)
  have kr : ∀ k ∈ readyEqLocs, k.copy s.regs (g s.regs) = g s.regs := fun k hk =>
    hkeep k (List.mem_append_right _ hk)
  have e := fun (k : Loc) (hk : k ∈ readyEqLocs) => kr k hk
  simp only [readyEqLocs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e
  have eqs : ReadyRegsEq s.regs (g s.regs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun r : Regs => Register._EDSCR.get r) e1; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => Register.MDCCSR_EL0.get r) e2; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => Register.OSECCR_EL1.get r) e3; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => (EDECR).get r) e4; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => (MDSCR_EL1).get r) e5; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => (SPESampleInFlight).get r) e6; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => r.PSTATE.EL) e7; simpa [Loc.copy, PField.set, PField.get] using this.symm
    · have := congrArg (fun r : Regs => r.PSTATE.nRW) e8; simpa [Loc.copy, PField.set, PField.get] using this.symm
    · have := congrArg (fun r : Regs => r.FeatureImpl) e9; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => Register.SCR_EL3.get r) e10; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => Register.NUM_PMU_COUNTERS.get r) e11; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => r.__emulator_termination_opcode) e12; simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => Register.EDESR.get r) e13; simpa [Loc.copy] using this.symm
  exact cycleExecReady_of_regs s (g s.regs) phase agree eqs hbtt

/-- **H-set (general).** A framed register update whose footprint overlaps nothing execution readiness reads
keeps `CycleExecReady`. -/
theorem cycleExecReady_frames_disjoint (fp : Footprint) (g : Regs → Regs) (fr : fp.Frames g) (s : State)
    (hd : ∀ k ∈ readyLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := g s.regs} := by
  have hd' : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false := by
    intro k hk
    apply hd k
    simp only [readyLocs, readyRegLocs, List.mem_append] at hk ⊢
    rcases hk with h | h
    · exact .inl h
    · exact .inr (.inl h)
  have hb : LocAlg.AgreeAt (.field .Branchtypetaken) s.regs (g s.regs) :=
    LocAlg.agreeAt_symm (LocAlg.frames_unchanged fr
      (hd _ (by simp [readyLocs, readyRegLocs])) s.regs)
  have hb' : (g s.regs).Branchtypetaken = s.regs.Branchtypetaken := by
    have := congrArg (fun r : Regs => r.Branchtypetaken) (agreeAt_get hb); simpa [Loc.copy] using this.symm
  refine cycleExecReady_frames_value fp g fr s hd' ?_ phase
  unfold BttNotReset; rw [hb']; exact ((cycleExecReady_iff s).1 phase).1.btt

theorem readySet_hSet (g : State → Regs → Regs) (fp : Footprint) (h : ReadySet g fp) (fr : ∀ s, fp.Frames (g s))
    (s : State) (phase : CycleExecReady s) : CycleExecReady {s with regs := g s s.regs} :=
  cycleExecReady_frames_value fp (g s) (fr s) s h.1 (h.2 s s.regs ((cycleExecReady_iff s).1 phase).1.btt) phase

/-- An update disjoint from every readiness read satisfies `ReadySet`. -/
theorem readySet_of_disjoint (g : State → Regs → Regs) (fp : Footprint) (fr : ∀ s, fp.Frames (g s))
    (hd : ∀ k ∈ readyLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false) : ReadySet g fp := by
  refine ⟨fun k hk => hd k (by
    simp only [readyLocs, readyRegLocs, List.mem_append] at hk ⊢
    rcases hk with h | h
    · exact .inl h
    · exact .inr (.inl h)), fun s r hr => ?_⟩
  have hb : LocAlg.AgreeAt (.field .Branchtypetaken) r (g s r) :=
    LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s) (hd _ (by simp [readyLocs, readyRegLocs])) r)
  have hb' : (g s r).Branchtypetaken = r.Branchtypetaken := by
    have := congrArg (fun r : Regs => r.Branchtypetaken) (agreeAt_get hb); simpa [Loc.copy] using this.symm
  unfold BttNotReset at hr ⊢; rw [hb']; exact hr

/-- The branch forms' `Branchtypetaken := kind` update satisfies `ReadySet` when `kind` is not RESET. -/
theorem readySet_btt (kind : BranchType) (hk : kind ≠ BranchType.BranchType_RESET) :
    ReadySet (fun _ => Register.Branchtypetaken.set kind) [.field .Branchtypetaken] := by
  refine ⟨by decide +kernel, fun _ r _ => ?_⟩
  unfold BttNotReset
  exact hk

/-- Non-vacuity: the direct-branch hint. -/
theorem readySet_btt_dir :
    ReadySet (fun _ => Register.Branchtypetaken.set .BranchType_DIR) [.field .Branchtypetaken] :=
  readySet_btt _ (fun h => BranchType.noConfusion h)

/-- Negative control: a RESET hint write does not satisfy `ReadySet`. -/
theorem not_readySet_reset (r : Regs) (s : State) (hr : BttNotReset r) :
    ¬ ReadySet (fun _ => Register.Branchtypetaken.set .BranchType_RESET) [.field .Branchtypetaken] :=
  fun h => h.2 s r hr rfl

/-- ADD (immediate) writes nothing execution readiness reads. -/
theorem addImm_disjoint : ∀ k ∈ readyLocs, ∀ l ∈ gprLocs ++ [.field .SP_EL0, .bInt .SEE],
    LocAlg.overlap k l = false := by
  decide +kernel

/-- Every non-GPR/Z location the walked witnesses write outside the branch registers is disjoint from `readyLocs`. -/
theorem censusDataLocs_disjoint : ∀ k ∈ readyLocs, ∀ l ∈ censusDataLocs, LocAlg.overlap k l = false := by
  decide +kernel

/-- Negative control: the readiness reads do see `PSTATE.EL`, so the disjointness check is not vacuous. -/
theorem readyLocs_sees_el : ¬ ∀ k ∈ readyLocs, LocAlg.overlap k (.pstate .EL) = false := by
  decide +kernel

theorem censusDataLocs_eq : censusDataLocs =
    [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .bBool .SPESampleSubclassValid,
     .field .SP_EL0, .field .FPSR, .nzcv, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
     .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible,
     -- EL0-writable system state (sys forms, rows 5-8): PSTATE masks and controls (entry reads, so T-mode only)
     .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .DIT, .pstate .SSBS, .pstate .TCO,
     .field .FPCR, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDR2_EL0,
     .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMSELR_EL0, .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64 .PMCNTENSET_EL0,
     .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMSWINC_EL0, .bBitVec_64 .PMXEVCNTR_EL0,
     .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTV_CVAL_EL0,
     .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0, .bInt .__clock_divider, .bInt .__last_cycle_count,
     -- exclusive monitor and wait state (ct-1)
     .bBool .__ExclusiveMonitorSet, .bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
     .bBitVec_32 ._DormantCtlReg, .field .RC, .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
     .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2, .bBitVec_64 .CNTHV_CVAL_EL2, .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2, .bBitVec_64 .CNTHVS_CVAL_EL2] := by
  unfold censusDataLocs; rfl

theorem s3DataLocs_eq : s3DataLocs = (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++ censusDataLocs := by
  unfold s3DataLocs; rfl

theorem s3DataLocs_disjoint : ∀ k ∈ readyLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  decide +kernel


end

end IsaWitness.Std.Cycle.Proof
