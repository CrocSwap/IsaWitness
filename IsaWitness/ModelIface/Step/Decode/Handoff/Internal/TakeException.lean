/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeExceptionPart0
meta import Lean

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

open Lean Elab Command in
local elab "#pe_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| pe_steps)
  propGenRun root (mkIdent `IsaWitness.Std.UserView.Decode.KeepsPostExc)
    (mkIdent `IsaWitness.Std.UserView.Decode.PEAuto) script 0 none

#pe_gen ArmFull.Functions.MaybeZeroSVEUppers
#pe_gen ArmFull.Functions.AArch64_MaybeZeroRegisterUppers
#pe_gen ArmFull.Functions.RestoreTransactionCheckpointParameterised
#pe_gen ArmFull.Functions.GetPSRFromPSTATE
#pe_gen ArmFull.Functions.BRBEException
#pe_gen ArmFull.Functions.GetCurrentEXLOCKEN
#pe_gen ArmFull.Functions.InsertIESBBeforeException
#pe_gen ArmFull.Functions.undefined_TMFailure
#pe_gen ArmFull.Functions.HaveBRBExt
#pe_gen ArmFull.Functions.HaveBTIExt
#pe_gen ArmFull.Functions.HaveDoubleFaultExt
#pe_gen ArmFull.Functions.HaveFeatNMI
#pe_gen ArmFull.Functions.HaveGCS
#pe_gen ArmFull.Functions.HaveIESB
#pe_gen ArmFull.Functions.HaveMTEExt
#pe_gen ArmFull.Functions.HaveNV2Ext
#pe_gen ArmFull.Functions.HaveNVExt
#pe_gen ArmFull.Functions.HavePANExt
#pe_gen ArmFull.Functions.HaveSME
#pe_gen ArmFull.Functions.HaveSSBSExt
#pe_gen ArmFull.Functions.HaveTME
#pe_gen ArmFull.Functions.HaveUAOExt

theorem branchTo_pe {k_N : Nat} (target : BitVec k_N) (b : BranchType)
    (hb : b ≠ BranchType.BranchType_RESET) (c : Bool) :
    KeepsPostExc (BranchTo target b c) := by
  unfold BranchTo
  refine pe_bind (pe_hint b hb) fun _ => ?_
  pe_steps

theorem failTransaction1_pe (f : TMFailure) (c b : Bool) (r : BitVec 15) :
    KeepsPostExc (ArmFull.Functions.FailTransaction__1 f c b r) := by
  unfold ArmFull.Functions.FailTransaction__1
  repeat' (first
    | (ev_head ArmFull.Functions.BranchTo; refine branchTo_pe _ _ (by intro h; cases h) _)
    | pe_steps)

theorem failTransaction_pe (f : TMFailure) (c : Bool) :
    KeepsPostExc (ArmFull.Functions.FailTransaction f c) := by
  unfold ArmFull.Functions.FailTransaction
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction__1; exact failTransaction1_pe _ _ _ _)
    | pe_steps)

theorem halt1_pe (r : BitVec 6) (a : Bool) :
    KeepsPostExc (ArmFull.Functions.Halt__1 r a) := by
  unfold ArmFull.Functions.Halt__1
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | pe_steps)

theorem halt_pe (r : BitVec 6) :
    KeepsPostExc (ArmFull.Functions.Halt r) := by
  unfold ArmFull.Functions.Halt
  repeat' (first
    | (ev_head ArmFull.Functions.Halt__1; exact halt1_pe _ _)
    | pe_steps)

theorem checkExceptionCatch_pe (e : Bool) :
    KeepsPostExc (ArmFull.Functions.CheckExceptionCatch e) := by
  unfold ArmFull.Functions.CheckExceptionCatch
  repeat' (first
    | (ev_head ArmFull.Functions.Halt; exact halt_pe _)
    | pe_steps)

theorem takeExceptionInDebugState_pe (el : BitVec 2) (rec : ExceptionRecord) :
    KeepsPostExc (ArmFull.Functions.AArch64_TakeExceptionInDebugState el rec) := by
  unfold ArmFull.Functions.AArch64_TakeExceptionInDebugState
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | pe_steps)

theorem takeException_pe (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    KeepsPostExc (ArmFull.Functions.AArch64_TakeException el rec ret off) := by
  unfold ArmFull.Functions.AArch64_TakeException
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | ev_read_pstate_bind
    | (ev_head Bind.bind; refine pe_bind ?_ (fun _ => ?_))
    | (ev_head ite; refine pe_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head dite; refine pe_dite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact pe_pure _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact pe_read _)
    | (ev_head ArmFull.readReg; exact pe_read _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
       first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl)
             | (refine pe_writePState _ ?_; first | assumption | rfl))
    | (ev_head ArmFull.writeReg;
       first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl)
             | (refine pe_writePState _ ?_; first | assumption | rfl))
    | (ev_head ArmFull.occLabel; exact pe_occLabel _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact pe_occLabel_pre _)
    | (ev_head ArmFull.undefined_bitvector_at; exact pe_undefBV _ _)
    | (ev_head ArmFull.undefined_bool_at; exact pe_undefBool _ _)
    | (ev_head ArmFull.undefined_int_at; exact pe_undefInt _ _)
    | (ev_head ArmFull.assert; exact pe_assert _ _)
    | (ev_head ArmFull.Functions.BranchTo; refine branchTo_pe _ _ (by intro h; cases h) _)
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState;
       exact takeExceptionInDebugState_pe _ _)
    | (ev_head ArmFull.Functions.TakeUnmaskedPhysicalSErrorInterrupts;
       exact PEAuto.TakeUnmaskedPhysicalSErrorInterrupts _)
    | (ev_head ArmFull.Functions.CheckExceptionCatch; exact checkExceptionCatch_pe _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | ev_casesOn
    | ev_cases
    | ev_known_i IsaWitness.Std.UserView.Decode.PEAuto
    | assumption
    | rfl)

def NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s v t, m s ≠ .ok v t

theorem noOk_bind_right {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := by
  intro s v t h
  change EStateM.bind x k s = .ok v t at h
  cases ox : x s with
  | ok a u => rw [EStateM.bind, ox] at h; exact hk a u v t h
  | error e u => rw [EStateM.bind, ox] at h; cases h

theorem noOk_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → NoOk a) (hb : ¬ p → NoOk b) : NoOk (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h

theorem noOk_endOfInstruction : NoOk (EndOfInstruction ()) := by
  intro s v t h
  simp [EndOfInstruction, sailThrow, PreSail.sailThrow, EStateM.throw] at h

theorem takeExceptionInDebugState_noOk (el : BitVec 2) (rec : ExceptionRecord) :
    NoOk (AArch64_TakeExceptionInDebugState el rec) := by
  unfold AArch64_TakeExceptionInDebugState
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem takeException_noOk (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    ∀ s v t, AArch64_TakeException el rec ret off s ≠ .ok v t := by
  change NoOk (AArch64_TakeException el rec ret off)
  unfold AArch64_TakeException
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState;
       exact takeExceptionInDebugState_noOk _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem takeException_btt_a64 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State) (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    KeepsBtt (AArch64_TakeException el rec ret off) s := by
  intro _
  have h := takeException_pe el rec ret off s hb hn
  cases ox : AArch64_TakeException el rec ret off s with
  | ok v t => exact False.elim (takeException_noOk el rec ret off s v t ox)
  | error e t =>
    rw [ox] at h
    cases e with
    | User _ => simpa only [ox, stateOf, PostExcOK] using h.2
    | _ => simpa only [ox, stateOf, PostExcOK] using h

theorem takeException_user_eq (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State) (e : exception) (t : State)
    (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    e = .Error_ExceptionTaken () ∧ BttNotReset t.regs := by
  have hp := takeException_pe el rec ret off s hb hn
  rw [h] at hp
  exact hp

theorem takeException_resultOK_of_noME (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (noME : NoME (AArch64_TakeException el rec ret off) s) :
    ResultOK (AArch64_TakeException el rec ret off s) := by
  cases ox : AArch64_TakeException el rec ret off s with
  | ok v t => exact False.elim (takeException_noOk el rec ret off s v t ox)
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨he, hbt⟩ := takeException_user_eq el rec ret off s u t hb hn ox
      exact ⟨Or.inr (congrArg Sail.Error.User he), hbt⟩
    | _ =>
      rcases (noME_iff.1 noME) _ t ox with ⟨_, he⟩
      cases he

end IsaWitness.Std.UserView.Decode

end
