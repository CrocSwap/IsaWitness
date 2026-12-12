/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3InterruptTransport
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3InterruptTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public import IsaWitness.Std.Cycle.Proof.EntryFetchCases
public import IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
public import IsaWitness.Std.Release.Premises.CycleSvcAbsent
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.Cycle.Proof.S3PartInterrupt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Interrupts and fetch exceptions have no observed SVC and preserve projected registers.
Only executions reaching the real decoder remain. -/
public theorem entry_before_exec (real : Type) [SailReal real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3Hyp inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    (Boundary.cycleSvcWord s = none ∧ projRegs t = projRegs s) ∨
    ∃ sF sX drawn w, ReachExec s sF sX drawn w := by
  have hoff := H.ready.cfg.debugOff
  obtain ⟨req, s0, hdraws, hsame⟩ := cycleDraws_same s
  have hExec0 : CycleExecReady s0 := cycleExecReady_of_same (cycleExecReady_of_hyp H) hsame
  have hInt0 : CycleInterruptEntryConfig s0.regs := hsame.1 ▸ H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]; exact edscrOk_of_off H.ready.cfg.debugOff
  rcases takePendingInterrupts_transported s0 req hExec0 hInt0 hEdscr0 with
    ⟨s1, htpi, _⟩ | ⟨t, el, rec, off, cls, htpi, hcls, hkind, hel, helT, hrec0, hnoFar, hEdscrT⟩
  · obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ := s3_partPrefix inv s c acc H req s0 s1 hdraws htpi
    have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
    rcases fetch_projection_cases H.toS3HypBase hreach with ⟨w, sF, hF⟩ | ⟨tE, v, hF, hend, eq⟩
    · obtain ⟨sX, hmid⟩ := s3_partMid inv s c acc H s4 drawn w sF hreach hF
      exact .inr ⟨sF, sX, drawn, w, s4, hreach, hF, hmid⟩
    · have hbody : (do
          let pc ← userFetchAddr
          let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
          userMid fetched.1 fetched.2
          (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
          (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User (.Error_ExceptionTaken ())) tE := by
        simp only [bind, EStateM.bind, hfa, hF]
      have hv := topLevel_of_body real s hoff hdraws htpi hreset
        (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1)
      cases hc.symm.trans hv
      exact .inl ⟨cycleSvcWord_fetch_error H.ready.aarch64 H.hnoReset hreach hF, eq⟩
  · have hv := interruptCatch_taken req (do resetCheck; (userBody (real := real) : SailM Unit)) htpi
    rw [topLevel_eq real s hoff] at hc
    simp only [bind, EStateM.bind, hdraws] at hc
    have teq := (EStateM.Result.ok.inj (hc.symm.trans hv)).2
    have hp := (takePendingInterrupts_projRegs s0 req hExec0 hInt0 hEdscr0 _ htpi).choose_spec.2
    refine .inl ⟨?_, (congrArg projRegs teq).trans (hp.trans (projRegs_congr hsame.1))⟩
    unfold Boundary.cycleSvcWord
    cases he : SvcDecode.cycleA64Word s with
    | none => rfl
    | some w =>
      obtain ⟨_, _, _, _, h, no, _⟩ := cycleA64Word_iff.mp he
      cases hdraws.symm.trans (cycleDraws_of_reachesPending h)
      cases htpi.symm.trans no

end IsaWitness.Std.Cycle.Proof

