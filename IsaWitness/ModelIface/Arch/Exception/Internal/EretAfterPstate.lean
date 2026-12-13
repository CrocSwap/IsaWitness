/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPostSurvey
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPostSurvey
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.Register ArmFull.BranchType
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

omit hMF in
/-- The source continuation after the model restores PSTATE. -/
public def eretAfterPstate (new_pc_in spsr : BitVec 64) (source_el : BitVec 2)
    (illegal_psr_state : Bool) : SailM Unit := do
  let new_pc : BitVec 64 := new_pc_in
  let _ : Unit := (ClearExclusiveLocal (ProcessorID ()))
  (SendEventLocal ())
  let new_pc ← (( do
    if ((illegal_psr_state && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 4)])) == 1#1))
        : Bool)
    then
      (do
        let unknownHigh ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec 32) )
        let new_pc := ((Sail.BitVec.updateSubrange new_pc 63 32 unknownHigh) : (BitVec 64))
        let unknownLow ← (( do (__UNKNOWN_bits 2) ) : SailM (BitVec 2) )
        let new_pc := ((Sail.BitVec.updateSubrange new_pc 1 0 unknownLow) : (BitVec 64))
        (pure (new_pc)))
    else
      (do
        let aarch32Target ← (( do (UsingAArch32 ()) ) : SailM Bool )
        if (aarch32Target : Bool)
        then
          (do
            let targetPstate ← (( do readReg PSTATE ) : SailM ProcState )
            let new_pc : (BitVec 64) :=
              if ((targetPstate.T == 1#1) : Bool)
              then (BitVec.update new_pc 0 (Bit 0#1))
              else (Sail.BitVec.updateSubrange new_pc 1 0 0b00#2)
            (pure (new_pc)))
        else
          (do
            let aarch64TargetPstate ← (( do readReg PSTATE ) : SailM ProcState )
            (AArch64_BranchAddr new_pc aarch64TargetPstate.EL))) ) : SailM (BitVec 64) )
  let hasBrbe ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (hasBrbe : Bool)
  then
    (do
      (BRBEExceptionReturn new_pc source_el))
  else (pure (()))
  let returningToAarch32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  if (returningToAarch32 : Bool)
  then
    (do
      let resetSme ← (( do
        if ((← do
             (HaveSME ())) : Bool)
        then
          (do
            let smePstate ← (( do readReg PSTATE ) : SailM ProcState )
            (pure (((smePstate.SM == 1#1) : Bool))))
        else (pure false) ) : SailM Bool )
      if (resetSme : Bool)
      then
        (do
          (ResetSVEState ()))
      else (pure (()))
      let branch_conditional : Bool := false
      (BranchTo (Sail.BitVec.extractLsb new_pc 31 0) BranchType_ERET branch_conditional))
  else
    (do
      (BranchToAddr new_pc BranchType_ERET))
  (CheckExceptionCatch false)

source_projection_frame illegalReturn_rmte :
  (fun (spsr : BitVec 64) => IllegalExceptionReturn spsr) using rmte

omit hMF in
public def eretClearInstructionStep (s : State) : State :=
  { s with regs := Register.__InstructionStep.set false s.regs }

/-- Expose the model's actual illegal-return query and PSTATE restoration on successful returns. -/
public theorem eretPostSurvey_afterPstate {pc spsr : BitVec 64} {s t : State}
    (run : eretPostSurvey pc spsr s = .ok () t) :
    ∃ (illegal : Bool) (u v : State),
      QueryD (IllegalExceptionReturn spsr) (eretClearInstructionStep s) illegal ∧
      (IllegalExceptionReturn spsr) (eretClearInstructionStep s) = .ok illegal u ∧
      SetPSTATEFromPSR__1 spsr illegal u = .ok () v ∧
      eretAfterPstate pc spsr s.regs.PSTATE.EL illegal v = .ok () t := by
  have cut : eretPostSurvey pc spsr s = (do
      let illegal ← IllegalExceptionReturn spsr
      SetPSTATEFromPSR__1 spsr illegal
      eretAfterPstate pc spsr s.regs.PSTATE.EL illegal) (eretClearInstructionStep s) := by
    simp only [eretPostSurvey, eretAfterPstate,
      bind, EStateM.bind, PreSail.readReg_apply]
    rfl
  rw [cut] at run
  obtain ⟨illegal, u, hu, rest⟩ := bind_ok run
  obtain ⟨⟨⟩, v, hv, tailRun⟩ := bind_ok rest
  have keep := illegalReturn_rmte spsr (eretClearInstructionStep s)
  rw [hu] at keep
  exact ⟨illegal, u, v, ⟨u, hu, congrArg Prod.fst keep, congrArg (fun q => q.2.1) keep,
    congrArg (fun q => q.2.2.1) keep, congrArg (fun q => q.2.2.2) keep⟩, hu, hv, tailRun⟩
end
end
end IsaWitness.Std.Exception.Iesb
