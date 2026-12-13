/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EretObserved
public import IsaWitness.ModelIface.Arch.Exception.Defs.EretObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretBranchReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPstateReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPstateReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretBranchReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretAfterPstate
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

omit hMF in
private def fixedPstate (p : ProcState) := (p.PM, p.PPEND, p.ZA, p.SM, p.Q, p.GE, p.IT, p.J, p.T,
    p.E, p.M)

private theorem projectProcStateIf {α : Type} (field : ProcState → α) (c : Prop) [Decidable c]
    (a b : ProcState) : field (if c then a else b) = if c then field a else field b := by
  by_cases h : c <;> simp [h]

private theorem eretPstate_fixed (q : EretQ) (d : EretDraws) (spsr : BitVec 64) (p : ProcState) :
    fixedPstate (eretPState q d spsr p) = fixedPstate p := by
  unfold eretPState fixedPstate
  dsimp only
  simp only [projectProcStateIf ProcState.PM,
    projectProcStateIf ProcState.PPEND,
    projectProcStateIf ProcState.ZA,
    projectProcStateIf ProcState.SM,
    projectProcStateIf ProcState.Q,
    projectProcStateIf ProcState.GE,
    projectProcStateIf ProcState.IT,
    projectProcStateIf ProcState.J,
    projectProcStateIf ProcState.T,
    projectProcStateIf ProcState.E,
    projectProcStateIf ProcState.M, ite_self]

omit hMF in
private def returnStateFootprint : Footprint :=
  eretFootprint [.bBool .__InstructionStep]

private theorem restore_return_state (s : Regs) (q : EretQ) (d : EretDraws) (spsr : BitVec 64) :
    returnStateFootprint.restore s
      { Register.__InstructionStep.set false s with
        PSTATE := eretPState q d spsr s.PSTATE
        ShouldAdvanceSS := false } = s := by
  let p := eretPState q d spsr s.PSTATE
  have fixed := eretPstate_fixed q d spsr s.PSTATE
  change fixedPstate p = fixedPstate s.PSTATE at fixed
  simp only [fixedPstate, Prod.mk.injEq] at fixed
  rcases fixed with ⟨pm, ppend, za, sm, qf, ge, it, j, tf, e, m⟩
  change returnStateFootprint.restore s
      { Register.__InstructionStep.set false s with PSTATE := p, ShouldAdvanceSS := false } = s
  simp only [returnStateFootprint, eretFootprint, Footprint.restore, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Loc.copy, PField.set,
        PField.get,
    pm, ppend, za, sm, qf, ge, it, j, tf, e, m]
  congr 1
  case e_bank_Bool =>
    change (s.bank_Bool.set .__InstructionStep false).set .__InstructionStep
      (s.bank_Bool .__InstructionStep) = s.bank_Bool
    rw [regmap_set_set, regmap_set_self]

private theorem fullReturnDisjoint : eretObservedFootprint.Pairwise Disj := by
  unfold eretObservedFootprint Disj
  decide

private theorem stepSubset : returnStateFootprint ⊆ eretObservedFootprint := by
  unfold returnStateFootprint eretObservedFootprint
  decide

private theorem addReturnEvent (s v : State) :
    eretObservedFootprint.restore s.regs (eretSignalEvent v).regs =
      eretObservedFootprint.restore s.regs v.regs :=
  restore_copy_mem fullReturnDisjoint
    (show Loc.bBitVec_1 .EventRegister ∈ eretObservedFootprint by
        unfold eretObservedFootprint; decide)
    s.regs { v.regs with bank_BitVec_1 := fun _ => 1#1 } v.regs

/-- Transport the architectural PSTATE, branch address and preservation receipt through the
modeled IESB survey and the complete exception-return continuation. -/
public theorem exceptionReturn_observed : ExceptionReturnObserved := by
  unfold ExceptionReturnObserved EretReceipt
  intro pc spsr s t ctx quiet run
  obtain ⟨haveA64, fromA64, _, toA64, _, _⟩ := (eretCtx_iff _ _).mp ctx
  have a64 : haveAArch64 s.regs = true := by
    unfold Query at haveA64
    rw [haveAArch64_run] at haveA64
    exact (EStateM.Result.ok.inj haveA64).1
  obtain ⟨u, ru, mu, tu, eu, afterSurvey⟩ := exceptionReturn_afterSurvey ctx run
  obtain ⟨illegal, beforeSs, restored, queryIllegal, actualIllegal, setPstate, afterPstate⟩ :=
    eretPostSurvey_afterPstate afterSurvey
  have beforeRegs : (eretClearInstructionStep u).regs = (eretClearInstructionStep s).regs := by
    unfold eretClearInstructionStep
    rw [ru]
  have illegalFrame := queryIllegal
  obtain ⟨checkState, checkRun, checkRegs, checkMem, checkTags, _⟩ := illegalFrame
  have actual := (EStateM.Result.ok.inj (actualIllegal.symm.trans checkRun)).2
  subst checkState
  have ssRegs : beforeSs.regs = (eretClearInstructionStep s).regs := checkRegs.trans beforeRegs
  have ssMem : beforeSs.mem = s.mem := checkMem.trans mu
  have ssTags : beforeSs.tags = s.tags := checkTags.trans tu
  have ssA64 : beforeSs.regs.PSTATE.nRW = 0#1 := by rw [ssRegs]; exact fromA64
  obtain ⟨ss, d, querySs, restoredRegs, restoredN, restoredMem, restoredTags⟩ :=
    setPstateFromPsr_receipt 0#64 ssA64 toA64 setPstate
  have restoredA64 : haveAArch64 restored.regs = true := by
    rw [restoredRegs, ssRegs]
    exact a64
  obtain ⟨target, beforeBranch, _, addressFrame, tailRun⟩ :=
    eretAfterPstate_address restoredA64 restoredN toA64 afterPstate
  have branchRegs : beforeBranch.regs = (eretSignalEvent restored).regs :=
    congrArg Prod.fst addressFrame
  have branchA64 : haveAArch64 beforeBranch.regs = true := by rw [branchRegs]; exact restoredA64
  have branchN : beforeBranch.regs.PSTATE.nRW = 0#1 := by rw [branchRegs]; exact restoredN
  have branchQuiet : CatchQuiet beforeBranch := by
    unfold CatchQuiet at quiet ⊢
    rw [branchRegs]
    rw [show (eretSignalEvent restored).regs.bank_BitVec_64 .OSECCR_EL1 =
      restored.regs.bank_BitVec_64 .OSECCR_EL1 from rfl, restoredRegs, ssRegs]
    exact quiet
  obtain ⟨endPc, endPstate, endBranch, endRestore, endMem, endTags⟩ :=
    eretBranchAndCatch_frame target u.regs.PSTATE.EL branchA64 branchN branchQuiet tailRun
  have restoredEq : restored.regs =
      { (eretClearInstructionStep s).regs with
        PSTATE := eretPState (eretQueries s.regs illegal ss target) d spsr s.regs.PSTATE
        ShouldAdvanceSS := false } := by
    rw [restoredRegs, ssRegs]
    unfold eretPState eretQueries eretClearInstructionStep
    rfl
  have restoredFrame : returnStateFootprint.restore s.regs restored.regs = s.regs := by
    rw [restoredEq]
    exact restore_return_state _ _ _ _
  have frameBeforeBranch : eretObservedFootprint.restore s.regs beforeBranch.regs = s.regs := by
    rw [branchRegs, addReturnEvent]
    exact restore_mono returnStateFootprint (by decide) _ stepSubset
      fullReturnDisjoint _ _ restoredFrame
  have branchMem : beforeBranch.mem = restored.mem := congrArg (fun q => q.2.1) addressFrame
  have branchTags : beforeBranch.tags = restored.tags := congrArg (fun q => q.2.2.1) addressFrame
  refine ⟨illegal, ss, target, d, eretClearInstructionStep u, beforeSs, beforeRegs, mu, tu, eu,
    queryIllegal, actualIllegal, querySs, ?_, endPc, endBranch,
    restore_trans fullReturnDisjoint _ _ _ frameBeforeBranch endRestore,
    endMem.trans (branchMem.trans (restoredMem.trans ssMem)),
    endTags.trans (branchTags.trans (restoredTags.trans ssTags))⟩
  rw [endPstate, branchRegs]
  exact congrArg Regs.PSTATE restoredEq

/-- Apply the observed-return receipt to a concrete successful model execution. -/
public theorem eretReceipt_of_ok {pc spsr : BitVec 64} {s t : State}
    (ctx : EretCtx spsr s) (quiet : CatchQuiet s)
    (run : AArch64_ExceptionReturn pc spsr s = .ok () t) : EretReceipt spsr s t := by
  have observed := exceptionReturn_observed
  unfold ExceptionReturnObserved at observed
  exact observed pc spsr s t ctx quiet run

end IsaWitness.Std.Exception.Iesb

