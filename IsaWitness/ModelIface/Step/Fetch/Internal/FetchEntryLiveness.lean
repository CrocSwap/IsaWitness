/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The routed stage-1 instruction-fetch abort reaches its architectural exception outcome. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open ArmFull.Register

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def fetchAbortRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit)
    (vaddress : (BitVec 64)) (fault : FaultRecord) : SailM Unit :=
  do
  let w__0 ← (( do (IsDebugException fault) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
      then
        (do
          let w__2 ← (( do
            (pure ((← do
                  (UsingAArch32 ())) && ((fault.debugmoe == DebugException_VectorCatch) : Bool))) )
            : SailM Bool )
          if (w__2 : Bool)
          then
            (do
              (AArch64_VectorCatchException fault))
          else
            (do
              (AArch64_BreakpointException fault)))
      else
        (do
          (AArch64_WatchpointException vaddress fault)))
  else
    (do
      let w__4 ← (( do
        if (((bne fault.gpcf.gpf GPCF.GPCF_None) : Bool) : Bool)
        then
          (do
            (ReportAsGPCException fault))
        else (pure false) ) : SailM Bool )
      if (w__4 : Bool)
      then
        (do
          (TakeGPCException vaddress fault))
      else
        (do
          if ((BEq.beq fault.access.acctype AccessType.AccessType_IFETCH) : Bool)
          then
            (do
              (instructionAbortRoute onEntry vaddress fault))
          else
            (do
              (AArch64_DataAbort vaddress fault))))

theorem fetchAbortRoute_agrees : fetchAbortRoute AArch64_TakeException = AArch64_Abort := by
  unfold fetchAbortRoute AArch64_Abort
  rw [instructionAbortRoute_agrees]

private theorem fetchChecked (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (hp : featureAt s.regs .FEAT_PFAR = false)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault) :
    ∃ out, fetchAbortRoute (checkCut (CutFacts s .Exception_InstructionAbort)) va fault s = .ok ()
        out :=
      by
  let next := checkCut (CutFacts s .Exception_InstructionAbort)
  obtain ⟨u, hDebug, uRegs, _, _, _⟩ := rq_isDebugException s fault shape s (same_refl' s)
  have hKind : (fault.access.acctype == .AccessType_IFETCH) = true := by rw [fetch]; rfl
  have hGpc : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  have route : fetchAbortRoute next va fault s = instructionAbortRoute next va fault u := by
    simp only [fetchAbortRoute, bind, EStateM.bind, hDebug, Bool.false_eq_true, ite_false, ite_true,
      hGpc, pure_apply, hKind]
  rw [route]
  have userU := userCtx_congr user uRegs
  have noAsync : fault.statuscode ≠ .Fault_AsyncExternal := by
    rcases shape.code with h | h | h | h | h <;> rw [h] <;> intro he <;> cases he
  obtain ⟨Y, t, ⟨rec, b, bs, kept, y⟩, ts, ht⟩ :=
    instructionAbortRoute_lead next va fault u _ false _ _ shape.noGpc (Or.inl userU.el0)
      noAsync (rq_isExternalAbort u fault shape) (rq_dfault u) (rq_rme u)
      (rq_el2Enabled u userU.noAArch32Above.2.2) (rq_isSecondStage u fault shape)
      (fun t same => keeps_absyn _ _ _ _ t (userCtx_congr userU same.1) shape)
  obtain ⟨s', hSyn, _, _, _, _⟩ := kept
  have bRegs : b.regs = s.regs := bs.1.trans uRegs
  have bPfar : featureAt b.regs .FEAT_PFAR = false := by rwa [bRegs]
  obtain ⟨rKind, rPa⟩ := instructionAbortSyndrome_fields _ _ _ b s' rec shape bPfar hSyn
  obtain ⟨final, hLog, logRegs⟩ : ∃ out, take_exception (some fault) t = .ok () out ∧
      out.regs = t.regs := ⟨_, rfl, rfl⟩
  have checked : CutFacts s .Exception_InstructionAbort rec final :=
    ⟨congrArg noSS (logRegs.trans (ts.1.trans uRegs)), rKind, rPa⟩
  refine ⟨final, ?_⟩
  rw [ht, y]
  simp only [bind, EStateM.bind, hLog, show ∀ el ret off,
             next el rec ret off final = .ok () final from
    fun el ret off => checkCut_of_facts checked el ret off]


theorem fetchAbortRoute_taken (f : Form) (va : BitVec 64) (fault : FaultRecord) (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (fetch : fault.access.acctype = .AccessType_IFETCH) (shape : TranslationFaultShape fault)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      fetchAbortRoute next va fault s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) t := by
  have noPfar : featureAt s.regs .FEAT_PFAR = false := configuration.2.2.2.2.2.1
  have facts := checkedCut (fun k => fetchAbortRoute k va fault) s entry el rec ret off routed _
    (fetchChecked va fault s (Debug.UserCtx.of_ready ready) noPfar fetch shape)
  obtain ⟨t, ht⟩ := take_at_known_cut f s entry .Exception_InstructionAbort el rec ret off
    ready configuration ctx quiet facts
        ((entryLivenessKind_iff _).mpr (.inl (.inr (.inr (.inl rfl))))) (by
      intro h
      simp [entryReportReadsLength_iff] at h)
  exact ⟨t, by rw [← fetchAbortRoute_agrees, routed, ht]⟩

end IsaWitness.Std.UserView

