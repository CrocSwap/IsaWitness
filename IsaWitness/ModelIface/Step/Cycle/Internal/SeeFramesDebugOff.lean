/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
/-!
# `Debug.Off` preservation under `SEE`-framed register updates (D989)

Proves `see_frames_keeps_debugOff_pf`: writing only `Register.SEE` (`Footprint.Frames [.bInt .SEE]`)
preserves `Debug.Off` (exact analogue of `S3PStateWrite.pstate_data_keeps_debugOff_pf`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.ModelIface.Step.SeeFramesDebugOff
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

private def safeNotSEE : Loc → Bool
  | .bInt .SEE => false
  | .vlow _ => false
  | _ => true

private theorem branchReads_safeNotSEE :
    Cycle.Proof.S3Narrow.branchReads.all safeNotSEE = true := by decide

private def setSee (r : Regs) (v : Int) : Regs :=
  { r with bank_Int := RegMap.set r.bank_Int .SEE v }

private theorem regMap_set_self {K : Type} [DecidableEq K] {V : Type} (m : K → V) (k : K) :
    RegMap.set m k (m k) = m := by
  funext x
  unfold RegMap.set
  split <;> simp_all

private theorem copy_self_safe (l : Loc) (hl : safeNotSEE l = true) (r : Regs) :
    l.copy r r = r := by
  cases l with
  | vlow _ => simp [safeNotSEE] at hl
  | pstate f => cases f <;> rfl
  | field f => cases f <;> rfl
  | z i => simp [Loc.copy]
  | _ => simp [Loc.copy, regMap_set_self]

private theorem copy_src_see (l : Loc) (hl : safeNotSEE l = true)
    (src dst : Regs) (v : Int) :
    l.copy (setSee src v) dst = l.copy src dst := by
  cases l with
  | vlow _ => simp [safeNotSEE] at hl
  | bInt k =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [safeNotSEE] at hl
    simp [Loc.copy, setSee, RegMap.set, hne]
  | pstate f => cases f <;> rfl
  | field f => cases f <;> rfl
  | _ => rfl

private theorem agree_see_step {ls : List Loc} (hnb : ls.all safeNotSEE = true)
    {r : Regs} (g : Regs → Regs) (hfr : Footprint.Frames [.bInt .SEE] g) :
    Agree ls r (g r) := by
  have heq : setSee (g r) (r.bank_Int .SEE) = r := hfr r
  generalize g r = r' at heq ⊢
  intro l hl
  have hnl : safeNotSEE l = true := List.all_eq_true.1 hnb l hl
  change l.copy r r' = r'
  rw [← heq, copy_src_see l hnl r' r']
  exact copy_self_safe l hnl r'

/-- Writing only `SEE` preserves `Debug.Off`. -/
theorem see_frames_keeps_debugOff_pf (s : State) (g : Regs → Regs)
    (hfr : Footprint.Frames [.bInt .SEE] g) (h : Debug.Off s) :
    Debug.Off { s with regs := g s.regs } := by
  let t : State := { s with regs := g s.regs }
  have heq : setSee (g s.regs) (s.regs.bank_Int .SEE) = s.regs := hfr s.regs
  have hag := agree_see_step branchReads_safeNotSEE (r := s.regs) g hfr
  obtain ⟨w, hedscr, hde, tda, st⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  have hwT : Exception.edscrB t.regs = w := by
    change Exception.edscrB (g s.regs) = w
    rw [← heq] at hw
    exact hw
  have hedscrT : Debug.Answers (EDSCR_read ()) t w := by
    rw [← hwT]
    exact hCfg.edscr_answers t
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hrawT : BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32 = 0#32 := by
    change BitVec.slice (Register.OSECCR_EL1.get (g s.regs)) 0 32 = 0#32
    rw [← heq] at hraw
    exact hraw
  have hedeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    rw [← hrawT]
    exact hCfg.edeccr_answers t
  have hspeT : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_branchReads (Cycle.Proof.S3Narrow.statisticalProfilingQuery ()) (sp_keep ())
      hag h.speOff
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL :=
    congrArg (fun r => r.PSTATE.EL) heq
  have hbrbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [hEL]
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.branchRecordAllowedQuery _) (br_keep _)
      hag h.brbeOff
  exact ⟨by have h0 := h.mdscr; rw [← heq] at h0; exact h0,
    ⟨⟨w, hedscrT, hde, tda, st⟩, hedeccrT,
     by have h0 := h.noHalt.edecr; rw [← heq] at h0; exact h0⟩,
    hspeT, by have h0 := h.speIdle; rw [← heq] at h0; exact h0, hbrbeT⟩

end IsaWitness.ModelIface.Step.SeeFramesDebugOff
