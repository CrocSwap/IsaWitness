/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3PStateWrite
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.ModelIface.Step.S3PStateWrite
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
    (hq : ActionRequires Cycle.Proof.S3Narrow.branchReads p)
    (hf : Preserves rmte p)
    (hagree : Agree Cycle.Proof.S3Narrow.branchReads s.regs r)
    (hans : Debug.Answers p s v) :
    Debug.Answers p { s with regs := r } v := by
  intro u hsame
  let u0 : State := { u with regs := s.regs }
  have hsame0 : Exception.Drive.Same s u0 := ⟨rfl, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
  obtain ⟨u0', hrun0, _⟩ := hans u0 hsame0
  have hag : Agree Cycle.Proof.S3Narrow.branchReads u0.regs u.regs := by
    change Agree Cycle.Proof.S3Narrow.branchReads s.regs u.regs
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

private def isElOrNrw : Loc → Bool
  | .pstate .EL => true
  | .pstate .nRW => true
  | .pstate _ => false
  | .nzcv => false
  | .vlow _ => false
  | _ => true

private theorem agreeAt_of_pstate_data (s : State) (f : ProcState → ProcState)
    (hEL : (f s.regs.PSTATE).EL = s.regs.PSTATE.EL)
    (hNRW : (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW)
    (l : Loc) (hl : isElOrNrw l = true) :
    UserView.LocAlg.AgreeAt l s.regs { s.regs with PSTATE := f s.regs.PSTATE } := by
  cases l with
  | pstate pf =>
    cases pf with
    | EL =>
      change Loc.copy (.pstate .EL) s.regs { s.regs with PSTATE := f s.regs.PSTATE } = _
      simp only [Loc.copy, PField.set, PField.get]
      generalize f s.regs.PSTATE = p at hEL ⊢
      cases p; simp_all
    | nRW =>
      change Loc.copy (.pstate .nRW) s.regs { s.regs with PSTATE := f s.regs.PSTATE } = _
      simp only [Loc.copy, PField.set, PField.get]
      generalize f s.regs.PSTATE = p at hNRW ⊢
      cases p; simp_all
    | _ => simp [isElOrNrw] at hl
  | field fld =>
    cases fld <;> rfl
  | gpr i =>
    change Loc.copy (.gpr i) s.regs { s.regs with PSTATE := f s.regs.PSTATE } = _
    simp only [Loc.copy]
    congr 1; simp [Vector.set_getElem_self]
  | z i =>
    change Loc.copy (.z i) s.regs { s.regs with PSTATE := f s.regs.PSTATE } = _
    simp only [Loc.copy]
    congr 1; simp [Vector.set_getElem_self]
  | nzcv => simp [isElOrNrw] at hl
  | vlow _ => simp [isElOrNrw] at hl
  | p i =>
    change Loc.copy (.p i) s.regs { s.regs with PSTATE := f s.regs.PSTATE } = _
    simp only [Loc.copy]
    congr 1; simp [Vector.set_getElem_self]
  | _ =>
    simp only [UserView.LocAlg.AgreeAt, Loc.copy]
    congr 1
    funext x; simp [RegMap.set]; rintro rfl; rfl

private theorem agree_of_all_elOrNrw (ls : List Loc) (hall : ls.all isElOrNrw = true)
    (s : State) (f : ProcState → ProcState)
    (hEL : (f s.regs.PSTATE).EL = s.regs.PSTATE.EL)
    (hNRW : (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW) :
    Agree ls s.regs { s.regs with PSTATE := f s.regs.PSTATE } := by
  intro l hl
  exact agreeAt_of_pstate_data s f hEL hNRW l (List.all_eq_true.1 hall l hl)

theorem pstate_data_keeps_debugOff_pf (s : State) (f : ProcState → ProcState)
    (hEL : (f s.regs.PSTATE).EL = s.regs.PSTATE.EL)
    (hNRW : (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW)
    (h : Debug.Off s) :
    Debug.Off { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } } := by
  let t : State := { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } }
  have hag := agree_of_all_elOrNrw Cycle.Proof.S3Narrow.branchReads (by decide) s f hEL hNRW
  obtain ⟨w, hedscr, hde, tda, st⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  have hedscrT : Debug.Answers (EDSCR_read ()) t w := by
    rw [← hw]
    exact hCfg.edscr_answers t
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hedeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    rw [← hraw]
    exact hCfg.edeccr_answers t
  have hspeT : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_branchReads (Cycle.Proof.S3Narrow.statisticalProfilingQuery ()) (sp_keep ())
      hag h.speOff
  have hbrbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    change Debug.Answers (BranchRecordAllowed (f s.regs.PSTATE).EL) t false
    rw [hEL]
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.branchRecordAllowedQuery _) (br_keep _)
      hag h.brbeOff
  exact ⟨h.mdscr, ⟨⟨w, hedscrT, hde, tda, st⟩, hedeccrT, h.noHalt.edecr⟩, hspeT, h.speIdle, hbrbeT⟩

theorem pstate_data_keeps_cfgAt_pf (s : State) (f : ProcState → ProcState) (va : BitVec 64)
    (hEL : (f s.regs.PSTATE).EL = s.regs.PSTATE.EL)
    (hNRW : (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW) :
    Translate.cfgAt { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } } va =
      Translate.cfgAt s va := by
  have hag := agree_of_all_elOrNrw ArchFacts.translationControlLocs (by decide) s f hEL hNRW
  exact IsaWitness.Std.ArchFacts.cfgAtControlLocal s
    { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } } va hag

private theorem writePSTATE_bind {α : Type} (x : ProcState) (k : Unit → SailM α) (s : State) :
    (writeReg Register.PSTATE x >>= k) s = k () { s with regs := { s.regs with PSTATE := x } } :=
  rfl

private theorem readPSTATE_bind {α : Type} (k : ProcState → SailM α) (s : State) :
    (readReg Register.PSTATE >>= k) s = k s.regs.PSTATE s :=
  rfl

theorem cpsr_allowed_run_pf (field : PSTATEField) (operand : BitVec 4) (s : State)
    (hf : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr]) :
    ∃ f : ProcState → ProcState,
      (f s.regs.PSTATE).EL = s.regs.PSTATE.EL ∧
      (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW ∧
      execute_aarch64_instrs_system_register_cpsr field operand s =
        .ok () { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun ps => { ps with SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 0]) },
      rfl, rfl, rfl⟩
  · exact ⟨fun ps => { ps with DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 0]) },
      rfl, rfl, rfl⟩
  · exact ⟨fun ps => { ps with TCO := BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 0]) },
      rfl, rfl, rfl⟩
  · refine ⟨fun ps =>
      { ps with
        D := ps.D ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 3]),
        A := ps.A ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 2]),
        I := ps.I ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 1]),
        F := ps.F ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 0]) },
      rfl, rfl, ?_⟩
    unfold execute_aarch64_instrs_system_register_cpsr
    simp only [readPSTATE_bind, writePSTATE_bind]
    rfl
  · refine ⟨fun ps =>
      { ps with
        D := ps.D &&& Complement.complement
          (BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 3])),
        A := ps.A &&& Complement.complement
          (BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 2])),
        I := ps.I &&& Complement.complement
          (BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 1])),
        F := ps.F &&& Complement.complement
          (BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand 0])) },
      rfl, rfl, ?_⟩
    unfold execute_aarch64_instrs_system_register_cpsr
    simp only [readPSTATE_bind, writePSTATE_bind]
    rfl

end IsaWitness.ModelIface.Step.S3PStateWrite
