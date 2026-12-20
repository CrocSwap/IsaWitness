/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.ModelIface.Step.S3ExecSet
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

private def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

source_projection_frame br_keep : fun (el : BitVec 2) => BranchRecordAllowed el using rmte

source_projection_frame sp_keep : fun (u : Unit) => StatisticalProfilingEnabled u using rmte

private theorem answers_of_branchReads {α : Type} {p : SailM α} {s : State} {r : Regs} {v : α}
    (hq : ActionRequires S3Narrow.branchReads p)
    (hf : Preserves rmte p)
    (hagree : Agree S3Narrow.branchReads s.regs r)
    (hans : Debug.Answers p s v) :
    Debug.Answers p { s with regs := r } v := by
  intro u hsame
  let u0 : State := { u with regs := s.regs }
  have hsame0 : Exception.Drive.Same s u0 := ⟨rfl, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
  obtain ⟨u0', hrun0, _⟩ := hans u0 hsame0
  have hag : Agree S3Narrow.branchReads u0.regs u.regs := by
    change Agree S3Narrow.branchReads s.regs u.regs
    rw [hsame.1]
    exact hagree
  have hrel := actionRequires_run hq (fun _ hl => hl) u0 u hag rfl
  rw [hrun0] at hrel
  cases hrun : p u with
  | ok v' u' =>
    rw [hrun] at hrel
    have hv : v' = v := hrel.1.symm
    subst hv
    have hrm := hf u
    rw [hrun] at hrm
    change (u'.regs, u'.mem, u'.tags, u'.events) = (u.regs, u.mem, u.tags, u.events) at hrm
    exact ⟨u', hrun, congrArg Prod.fst hrm, congrArg (fun p => p.2.1) hrm,
      congrArg (fun p => p.2.2.1) hrm, congrArg (fun p => p.2.2.2) hrm⟩
  | error e u' =>
    rw [hrun] at hrel
    exact hrel.elim

theorem agree_of_disjoint_pf {ls fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : ∀ k ∈ ls, ∀ l ∈ fp, LocAlg.overlap k l = false) (r : Regs) :
    Agree ls r (g r) :=
  fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged fr (hd k hk) r)

theorem agreeAt_trans_pf {l : Loc} {a b c : Regs}
    (h1 : LocAlg.AgreeAt l a b) (h2 : LocAlg.AgreeAt l b c) : LocAlg.AgreeAt l a c :=
  LocAlg.agreeAt_trans h1 h2

theorem cycleExecReady_of_agree_pf
    {s : State} {r : Regs}
    (hkeep : Agree (S3Narrow.branchReads ++ readyEqLocs) s.regs r)
    (hbtt : BttNotReset r) (phase : CycleExecReady s) :
    CycleExecReady { s with regs := r } := by
  let t : State := { s with regs := r }
  have agree : Agree S3Narrow.branchReads s.regs r :=
    fun k hk => hkeep k (List.mem_append_left _ hk)
  have kr : ∀ k ∈ readyEqLocs, k.copy s.regs r = r :=
    fun k hk => hkeep k (List.mem_append_right _ hk)
  have e := fun (k : Loc) (hk : k ∈ readyEqLocs) => kr k hk
  simp only [readyEqLocs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e
  have eqEdscr : Register._EDSCR.get r = Register._EDSCR.get s.regs := by
    have := congrArg (fun q : Regs => Register._EDSCR.get q) e1; simpa [Loc.copy] using this.symm
  have eqMdccsr : Register.MDCCSR_EL0.get r = Register.MDCCSR_EL0.get s.regs := by
    have := congrArg (fun q : Regs => Register.MDCCSR_EL0.get q) e2
    simpa [Loc.copy] using this.symm
  have eqOseccr : Register.OSECCR_EL1.get r = Register.OSECCR_EL1.get s.regs := by
    have := congrArg (fun q : Regs => Register.OSECCR_EL1.get q) e3
    simpa [Loc.copy] using this.symm
  have eqEdecr : Register.EDECR.get r = Register.EDECR.get s.regs := by
    have := congrArg (fun q : Regs => Register.EDECR.get q) e4; simpa [Loc.copy] using this.symm
  have eqMdscr : Register.MDSCR_EL1.get r = Register.MDSCR_EL1.get s.regs := by
    have := congrArg (fun q : Regs => Register.MDSCR_EL1.get q) e5
    simpa [Loc.copy] using this.symm
  have eqSpe : Register.SPESampleInFlight.get r = Register.SPESampleInFlight.get s.regs := by
    have := congrArg (fun q : Regs => Register.SPESampleInFlight.get q) e6
    simpa [Loc.copy] using this.symm
  have eqEl : r.PSTATE.EL = s.regs.PSTATE.EL := by
    have := congrArg (fun q : Regs => q.PSTATE.EL) e7
    simpa [Loc.copy, PField.set, PField.get] using this.symm
  have eqNrw : r.PSTATE.nRW = s.regs.PSTATE.nRW := by
    have := congrArg (fun q : Regs => q.PSTATE.nRW) e8
    simpa [Loc.copy, PField.set, PField.get] using this.symm
  have eqFeat : r.FeatureImpl = s.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) e9; simpa [Loc.copy] using this.symm
  have eqScr : Register.SCR_EL3.get r = Register.SCR_EL3.get s.regs := by
    have := congrArg (fun q : Regs => Register.SCR_EL3.get q) e10
    simpa [Loc.copy] using this.symm
  have eqPmu : Register.NUM_PMU_COUNTERS.get r = Register.NUM_PMU_COUNTERS.get s.regs := by
    have := congrArg (fun q : Regs => Register.NUM_PMU_COUNTERS.get q) e11
    simpa [Loc.copy] using this.symm
  have eqEmu : r.__emulator_termination_opcode = s.regs.__emulator_termination_opcode := by
    have := congrArg (fun q : Regs => q.__emulator_termination_opcode) e12
    simpa [Loc.copy] using this.symm
  have eqEdesr : Register.EDESR.get r = Register.EDESR.get s.regs := by
    have := congrArg (fun q : Regs => Register.EDESR.get q) e13; simpa [Loc.copy] using this.symm
  obtain ⟨h, security⟩ := phase
  obtain ⟨w, hedscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  have hedscrT : Debug.Answers (EDSCR_read ()) t w := by
    have heq : Exception.edscrB t.regs = Exception.edscrB s.regs := by
      simp only [Exception.edscrB, t, eqEdscr, eqMdccsr]
    rw [← hw, ← heq]
    exact hCfg.edscr_answers t
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hedeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have heq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := eqOseccr
    rw [← hraw, ← heq]
    exact hCfg.edeccr_answers t
  have hspeT : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_branchReads (S3Narrow.statisticalProfilingQuery ()) (sp_keep ()) agree h.off.speOff
  have hbrbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    change Debug.Answers (BranchRecordAllowed r.PSTATE.EL) t false
    rw [eqEl]
    exact answers_of_branchReads (S3Narrow.branchRecordAllowedQuery _) (br_keep _) agree
      h.off.brbeOff
  have fe : ∀ f, featureAt r f = featureAt s.regs f := fun f => by simp only [featureAt, eqFeat]
  refine ⟨⟨⟨?_, ⟨⟨w, hedscrT, hde, tda, status⟩, hedeccrT, ?_⟩, hspeT, ?_, hbrbeT⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hbtt⟩, ?_⟩
  · show _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get r) = 0#1 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get r) = 0#1
    rw [eqMdscr]; exact h.off.mdscr
  · show _get_EDECR_Type_RCE (Register.EDECR.get r) = 0#1 ∧
      _get_EDECR_Type_OSUCE (Register.EDECR.get r) = 0#1 ∧
      _get_EDECR_Type_SS (Register.EDECR.get r) = 0#1 ∧
      _get_EDECR_Type_PME (Register.EDECR.get r) = 0#1
    rw [eqEdecr]; exact h.off.noHalt.edecr
  · show Register.SPESampleInFlight.get r = false
    rw [eqSpe]; exact h.off.speIdle
  · show r.PSTATE.EL = 0#2
    rw [eqEl]; exact h.user.el0
  · show r.PSTATE.nRW = 0#1
    rw [eqNrw]; exact h.user.aarch64
  · show featureAt r .FEAT_AA32EL1 = false ∧ featureAt r .FEAT_AA32EL2 = false ∧
      featureAt r .FEAT_AA32EL3 = false
    rw [fe, fe, fe]; exact h.user.noAArch32Above
  · show SecurityEncodingValid r
    have hs := h.user.securityEncoding
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hs ⊢
    simp only [fe, eqScr]
    exact hs
  · show featureAt r .FEAT_AA64EL0 = true
    rw [fe]; exact h.user.aa64el0
  · show PmuCountersWellFormed r
    unfold PmuCountersWellFormed; rw [eqPmu]; exact h.user.pmuCounters
  · show EmulatorTerminationOff r
    unfold EmulatorTerminationOff; rw [eqEmu]; exact h.cycle.emulatorOff
  · show EdesrZero r
    unfold EdesrZero; rw [eqEdesr]; exact h.cycle.edesrZero
  · show NonSecureCycle r
    unfold NonSecureCycle Regime.haveEL at *
    simpa only [fe, eqScr] using security

theorem cycleExecReady_frames_value_pf (fp : Footprint) (g : Regs → Regs)
    (fr : Footprint.Frames fp g) (s : State)
    (hd : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false)
    (hbtt : BttNotReset (g s.regs)) (phase : CycleExecReady s) :
    CycleExecReady { s with regs := g s.regs } := by
  exact cycleExecReady_of_agree_pf (agree_of_disjoint_pf fr hd s.regs) hbtt phase

end IsaWitness.ModelIface.Step.S3ExecSet
