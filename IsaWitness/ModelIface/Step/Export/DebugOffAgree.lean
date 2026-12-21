/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import ArmFull.Fn.M0024
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `ModelIface.Step.Export.DebugOffAgree`: `Debug.Off` by register agreement (D2122 T6)

* `debugOff_of_agree`: `Debug.Off` carries from `s` to `t` with the same memory, tags and events
  when the registers agree on `debugOffLocs` (the `S3Narrow.branchReads` of the profiling
  queries, `MDSCR_EL1`, `OSECCR_EL1`, `EDECR`, `SPESampleInFlight`, `PSTATE.EL`) and `EDSCR`'s
  `HDE`, `TDA`, `STATUS` fields agree.
* `hde_pipeB`, `tda_pipeB`, `status_pipeB`: the prefix's `EDSCR` write (`PipeAdv`, then bits
  30..29) keeps those three fields.

Model-level half of `Release.TwoRun.CycleRegFrame` (rwcheck C9/C2t).
No timing guarantee follows.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Step.DebugOffAgree
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem agree_bank64 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    {reg : Bank_BitVec_64} (hm : Loc.bBitVec_64 reg ∈ ls) :
    r.bank_BitVec_64 reg = r'.bank_BitVec_64 reg := by
  have hc := congrArg (fun q : Regs => q.bank_BitVec_64 reg) (h _ hm)
  simpa [Loc.copy] using hc

private theorem agree_bank32 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    {reg : Bank_BitVec_32} (hm : Loc.bBitVec_32 reg ∈ ls) :
    r.bank_BitVec_32 reg = r'.bank_BitVec_32 reg := by
  have hc := congrArg (fun q : Regs => q.bank_BitVec_32 reg) (h _ hm)
  simpa [Loc.copy] using hc

section facts
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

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

/-- The registers `Debug.Off` reads, but `EDSCR` (compared by field). -/
@[expose] def debugOffLocs : List Loc :=
  Cycle.Proof.S3Narrow.branchReads ++
    [.bBitVec_64 .MDSCR_EL1, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
      .bBool .SPESampleInFlight, .pstate .EL]

private theorem get_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (l : Loc)
    (hl : l ∈ ls) : l.copy r r' = r' := h l hl

/-- **`Debug.Off` by register agreement** (same memory). -/
theorem debugOff_of_agree {s t : State} (h : Debug.Off s) (hm : t.mem = s.mem)
    (htags : t.tags = s.tags) (hev : t.events = s.events)
    (hag : Agree debugOffLocs s.regs t.regs)
    (hde : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
      _get_EDSCR_Type_HDE (Exception.edscrB s.regs))
    (htda : _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
      _get_EDSCR_Type_TDA (Exception.edscrB s.regs))
    (hst : _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
      _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)) :
    Debug.Off t := by
  have hS : ∀ {α : Type} {p : SailM α} {v : α}, Debug.Answers p { s with regs := t.regs } v →
      Debug.Answers p t v := by
    intro α p v ha u hu
    exact ha u ⟨hu.1, hu.2.1.trans hm, hu.2.2.1.trans htags, hu.2.2.2.trans hev⟩
  have hbr : Agree Cycle.Proof.S3Narrow.branchReads s.regs t.regs :=
    fun l hl => hag l (List.mem_append_left _ hl)
  have m64 : ∀ reg, Loc.bBitVec_64 reg ∈ debugOffLocs →
      t.regs.bank_BitVec_64 reg = s.regs.bank_BitVec_64 reg := fun reg hr =>
    (agree_bank64 hag hr).symm
  have m32 : ∀ reg, Loc.bBitVec_32 reg ∈ debugOffLocs →
      t.regs.bank_BitVec_32 reg = s.regs.bank_BitVec_32 reg := fun reg hr =>
    (agree_bank32 hag hr).symm
  have hmd : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs :=
    m64 .MDSCR_EL1 (by simp [debugOffLocs])
  have hos : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs :=
    m64 .OSECCR_EL1 (by simp [debugOffLocs])
  have hed : Register.EDECR.get t.regs = Register.EDECR.get s.regs :=
    m32 .EDECR (by simp [debugOffLocs])
  have hsp : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := by
    have hc := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight)
      (get_agree hag (.bBool .SPESampleInFlight) (by simp [debugOffLocs]))
    simpa [Loc.copy] using hc.symm
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := by
    have hc := congrArg (fun q : Regs => PField.EL.get q.PSTATE)
      (get_agree hag (.pstate .EL) (by simp [debugOffLocs]))
    exact hc.symm
  obtain ⟨w, hedscr, hde0, tda0, st0⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  subst hw
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hedeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have h0 := hCfg.edeccr_answers t
    rwa [hos, hraw] at h0
  have hspeT : Debug.Answers (StatisticalProfilingEnabled ()) t false := by
    apply hS
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.statisticalProfilingQuery ()) (sp_keep ())
      hbr h.speOff
  have hbrbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [hEL]
    apply hS
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.branchRecordAllowedQuery _) (br_keep _)
      hbr h.brbeOff
  exact ⟨hmd ▸ h.mdscr,
    ⟨⟨Exception.edscrB t.regs, hCfg.edscr_answers t,
      hde ▸ hde0, htda ▸ tda0, hst ▸ st0⟩,
      hedeccrT, hed ▸ h.noHalt.edecr⟩,
    hspeT, hsp ▸ h.speIdle, hbrbeT⟩

end facts

theorem hde_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_HDE (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_HDE y := by
  ext i hi
  match i, hi with
  | 0, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_HDE, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem tda_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_TDA (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_TDA y := by
  ext i hi
  match i, hi with
  | 0, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_TDA, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem status_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_STATUS
        (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_STATUS y := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_STATUS, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

end IsaWitness.ModelIface.Step.DebugOffAgree
