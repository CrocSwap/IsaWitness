/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.Register ArmFull.TMFailure ArmFull.BranchType
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

omit hMF in
/-- The source return after the transaction check and the IESB survey. -/
public def eretPostSurvey (new_pc_in spsr : BitVec 64) : SailM Unit := do
  let new_pc : (BitVec 64) := new_pc_in
  let _ : Unit := (SynchronizeContext ())
  writeReg __InstructionStep false
  let originalPstate ← (( do readReg PSTATE ) : SailM ProcState )
  let source_el : (BitVec 2) := originalPstate.EL
  let illegal_psr_state ← (( do (IllegalExceptionReturn spsr) ) : SailM Bool )
  (SetPSTATEFromPSR__1 spsr illegal_psr_state)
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

omit hMF in
private def eretTxNeeded : SailM Bool := do
  if ← HaveTME () then
    let tx ← readReg TSTATE
    pure (tx.depth >b 0)
  else pure false

omit hMF in
private def eretSyncRequired : SailM Bool := do
  if ← HaveIESB () then
    let control ← SCTLR_read__1 ()
    let sync := _get_SCTLRType_IESB control == 1#1
    if ← HaveDoubleFaultExt () then
      if sync then
        pure true
      else
        let ea ← readReg SCR_EL3
        let nmea ← readReg SCR_EL3
        if _get_SCR_EL3_Type_EA ea +++ _get_SCR_EL3_Type_NMEA nmea == 3#2 then
          let p ← readReg PSTATE
          pure (p.EL == EL3)
        else pure false
    else pure sync
  else pure false

source_projection_frame eretSctlr_rmte : SCTLR_read__1 () using rmte

private theorem eretSyncRequired_rmte : Preserves rmte eretSyncRequired := by
  simp only [eretSyncRequired, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | exact eretSctlr_rmte
    | rfl
    | intro _

omit hMF in
private def eretDraws : SailM Unit := do
  let _ ← undefined_bool_at (← occLabel 2454) ()
  let _ ← undefined_bool_at (← occLabel 2455) ()
  pure ()

private theorem eret_draws_rmte : Preserves rmte eretDraws := by
  intro s
  rfl

omit hMF in
private def eretPrefix : SailM Unit := do
  eretDraws
  if ← eretTxNeeded then FailTransaction .TMFailure_ERR false else pure ()
  if ← eretSyncRequired then TakeUnmaskedPhysicalSErrorInterrupts true else pure ()

private theorem eret_split (pc spsr : BitVec 64) :
    AArch64_ExceptionReturn pc spsr = (eretPrefix >>= fun _ => eretPostSurvey pc spsr) := by
  simp only [AArch64_ExceptionReturn, eretPrefix, eretDraws, eretTxNeeded, eretSyncRequired,
    eretPostSurvey, bind_assoc, pure_bind, ite_bind_eq, ite_true, Bool.false_eq_true, ite_false]

private theorem eretTxNeeded_false (s : State)
    (h : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    eretTxNeeded s = .ok false s := by
  unfold eretTxNeeded
  rcases h with hf | depth
  · simp [HaveTME, bind, EStateM.bind, hf, pure, EStateM.pure]
  · cases hf : featureAt s.regs .FEAT_TME <;>
      simp [HaveTME, bind, EStateM.bind, hf, depth, PreSail.readReg_apply,
        pure, EStateM.pure, GT.gt]

private theorem eret_prefix_frame {s t : State} {spsr : BitVec 64} (ctx : EretCtx spsr s)
    (h : eretPrefix s = .ok () t) : rmte t = rmte s := by
  obtain ⟨_, a64, _, _, noTx, _⟩ := (eretCtx_iff _ _).mp ctx
  have tx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases noTx with noTme | depth
    · exact .inl (query_feat .FEAT_TME false s noTme)
    · exact .inr depth
  unfold eretPrefix at h
  obtain ⟨_, u, hu, h⟩ := bind_ok h
  have frameU : rmte u = rmte s := by
    simpa only [hu, stateOf] using eret_draws_rmte s
  have regsU : u.regs = s.regs := congrArg Prod.fst frameU
  rw [bind_okS (eretTxNeeded_false u (regsU ▸ tx))] at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨survey, v, hv, h⟩ := bind_ok h
  have frameV : rmte v = rmte u := by
    simpa only [hv, stateOf] using eretSyncRequired_rmte u
  have frame := frameV.trans frameU
  cases survey with
  | false =>
      change EStateM.Result.ok () v = .ok () t at h
      cases h
      exact frame
  | true =>
      change TakeUnmaskedPhysicalSErrorInterrupts true v = .ok () t at h
      have regsV : v.regs = s.regs := congrArg Prod.fst frame
      have a64V : v.regs.PSTATE.nRW = 0#1 := regsV ▸ a64
      simpa only [h, stateOf] using (serror_preserves_of_a64 true v a64V).2.trans frame

/-- A successful source return reaches its post-survey body with unchanged registers, memory,
tags and events. The model can advance the oracle before this cut. -/
public theorem exceptionReturn_afterSurvey {pc spsr : BitVec 64} {s t : State}
    (ctx : EretCtx spsr s) (run : AArch64_ExceptionReturn pc spsr s = .ok () t) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags ∧ u.events = s.events ∧
      eretPostSurvey pc spsr u = .ok () t := by
  rw [eret_split] at run
  obtain ⟨⟨⟩, u, firstRun, tailRun⟩ := bind_ok run
  have frame := eret_prefix_frame ctx firstRun
  exact ⟨u, congrArg Prod.fst frame, congrArg (fun q => q.2.1) frame,
    congrArg (fun q => q.2.2.1) frame, congrArg (fun q => q.2.2.2) frame, tailRun⟩
end
end
end IsaWitness.Std.Exception.Iesb
