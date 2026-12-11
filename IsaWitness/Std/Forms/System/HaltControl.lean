/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.Std.Forms.System.HaltControl.Defs
import all IsaWitness.Std.Forms.System.HaltControl.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Forms.System.HaltControl

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem security_not_root (r : Regs) : Mem.security0 r ≠ .SS_Root := by
  unfold Mem.security0
  repeat' split
  all_goals intro impossible; cases impossible

private theorem invasive_run (s : State) :
    (match Mem.security0 s.regs with
    | .SS_NonSecure => ExternalInvasiveDebugEnabled ()
    | .SS_Secure => ExternalSecureInvasiveDebugEnabled ()
    | .SS_Realm => ExternalRealmInvasiveDebugEnabled ()
    | .SS_Root => ExternalRootInvasiveDebugEnabled ()) s = .ok (external s.regs) s := by
  cases ss : Mem.security0 s.regs
  case SS_NonSecure => simp only [external, ss]; rfl
  case SS_Secure =>
    have hSecure : SecureOnlyImplementation () s = .ok true s := secureOnly_run s
    cases h3 : haveEL s.regs EL3 <;>
      cases db : s.regs.bank_Signal .DBGEN == .Signal_High <;>
      cases sp : s.regs.bank_Signal .SPIDEN == .Signal_High <;>
      simp [external, ss, ExternalSecureInvasiveDebugEnabled, ExternalInvasiveDebugEnabled, hSecure,
        haveEL_run, h3, db, sp, bind, EStateM.bind, pure_apply, sail_ite_apply, PreSail.readReg_apply,
        Register.DBGEN, Register.SPIDEN, Regs.ref_Signal]
  case SS_Realm =>
    cases rme : featureAt s.regs .FEAT_RME <;>
      cases db : s.regs.bank_Signal .DBGEN == .Signal_High <;>
      simp [external, ss, ExternalRealmInvasiveDebugEnabled, ExternalInvasiveDebugEnabled,
        HaveRME, feature_run, rme, db, bind, EStateM.bind, pure_apply, sail_ite_apply, PreSail.readReg_apply,
        Register.DBGEN, Register.RLPIDEN, Regs.ref_Signal]
  case SS_Root => exact False.elim (security_not_root _ ss)

private theorem lock_run (s : State) (no32 : noAArch32Above s.regs) :
    DoubleLockStatus () s = .ok (locked s.regs) (skipState (lockSites s.regs) s) := by
  have hEl : ELUsingAArch32 EL1 s =
      .ok false (skipState (if hasEL3 s.regs then [490, 487, 488] else [487, 488]) s) := by
    rw [elUsing_run EL1 s (by decide), elUsingSites EL1 s no32 (by decide)]
    rfl
  have keep (ls : List Nat) : (skipState ls s).regs = s.regs :=
    BtiStep.bumpsState_regs ls s
  cases enabled : featureAt s.regs .FEAT_DoubleLock
  · simp [DoubleLockStatus, HaveDoubleLock, feature_run, enabled, locked, lockSites,
      bind, EStateM.bind, pure_apply, skipState]
  · cases lock : _get_OSDLR_EL1_Type_DLK (s.regs.bank_BitVec_64 .OSDLR_EL1) == 1#1 <;>
      cases pwr : _get_DBGPRCR_EL1_Type_CORENPDRQ (s.regs.bank_BitVec_64 .DBGPRCR_EL1) == 0#1 <;>
      cases status : haltedAt s.regs <;>
      simp [DoubleLockStatus, HaveDoubleLock, feature_run, enabled, hEl, locked, lockSites, keep,
        lock, pwr, status, halted_run, bind, EStateM.bind, pure_apply, sail_ite_apply, PreSail.readReg_apply,
        Register.OSDLR_EL1, Register.DBGPRCR_EL1, Regs.ref_BitVec_64]

private theorem securitySitesKeep (ls : List Nat) (s : State) : (skipState ls s).regs = s.regs :=
  BtiStep.bumpsState_regs ls s

private theorem allowed_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (sec : SecurityEncodingValid s.regs) :
    HaltingAllowed () s =
      .ok (haltingAllowed s.regs)
        (skipState (if haltedAt s.regs then [] else
          lockSites s.regs ++ (if locked s.regs then [] else Mem.security0Sites s.regs)) s) := by
  cases hs : haltedAt s.regs
  · let u := skipState (lockSites s.regs) s
    have keep : u.regs = s.regs := securitySitesKeep _ s
    have cur : CurrentSecurityState () u =
        .ok (Mem.security0 s.regs) (skipState (Mem.security0Sites s.regs) u) := by
      unfold CurrentSecurityState
      simp only [bind, EStateM.bind, PreSail.readReg_apply, pstate_get]
      rw [Mem.securityStateAtEL_run' _ (by rwa [keep]) _ (by rwa [keep]) (by rwa [keep]), keep]
    have hl : DoubleLockStatus () s = .ok (locked s.regs) u := lock_run s no32
    have inv := invasive_run (skipState (Mem.security0Sites s.regs) u)
    rw [securitySitesKeep, keep] at inv
    cases hlock : locked s.regs <;>
      simp only [HaltingAllowed, halted_run, hs, hl, hlock, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, ↓reduceIte,
        pure_apply, haltingAllowed, bind, EStateM.bind, cur, List.append_nil]
    · cases ss : Mem.security0 s.regs <;> simp only [ss] at inv ⊢ <;>
        simpa only [skipState, List.foldl_append, u] using inv
    · rfl
  · simp [HaltingAllowed, halted_run, hs, haltingAllowed, bind, EStateM.bind, pure_apply, skipState]

private theorem sameControl {r t : Regs} (h : Agree reads r t) :
    sites r = sites t ∧ allowed r = allowed t := by
  have f := agree_features h (by decide)
  have ed := agree_b32 h ._EDSCR (by decide)
  have md := agree_b64 h .MDCCSR_EL0 (by decide)
  have scr := agree_b64 h .SCR_EL3 (by decide)
  have lock := agree_b64 h .OSDLR_EL1 (by decide)
  have pwr := agree_b64 h .DBGPRCR_EL1 (by decide)
  have db := congrArg (fun q : Regs => q.bank_Signal .DBGEN) (h (.bSignal .DBGEN) (by decide))
  have sp := congrArg (fun q : Regs => q.bank_Signal .SPIDEN) (h (.bSignal .SPIDEN) (by decide))
  have rl := congrArg (fun q : Regs => q.bank_Signal .RLPIDEN) (h (.bSignal .RLPIDEN) (by decide))
  change r.bank_Signal .DBGEN = t.bank_Signal .DBGEN at db
  change r.bank_Signal .SPIDEN = t.bank_Signal .SPIDEN at sp
  change r.bank_Signal .RLPIDEN = t.bank_Signal .RLPIDEN at rl
  simp only [sites, allowed, hde, edscr, haltingAllowed, haltedAt, lockSites, locked, external,
    Mem.security0Sites, Mem.security0, Mem.nseNS, effectiveSCR_EL3_NS, rmeEL3, haveEL, hasEL3,
    featureAt_congr f, Register._EDSCR, Register.MDCCSR_EL0, Register.SCR_EL3, Register.OSDLR_EL1,
    Register.DBGPRCR_EL1, Register.DBGEN, Register.SPIDEN, Register.RLPIDEN, Regs.ref_BitVec_32,
    Regs.ref_BitVec_64, Regs.ref_Signal, ed, md, scr, lock, pwr, db, sp, rl]
  exact ⟨rfl, rfl⟩

theorem prog_reads (bti : Bool) : (prog bti).Reads reads := by
  have atEod : ∀ l ∈ BtiStep.btiReads, l ∈ reads := fun _ h => List.mem_append_right _ h
  exact .skip (fun _ _ h => (sameControl h).1) (.test (fun _ _ h => (sameControl h).2)
    (markCompatible_reads bti (.call (fun _ _ _ => rfl) (fun _ => .done)))
    (EodCases.eodW_reads atEod bti (.raise (fun _ _ _ => rfl))))

private noncomputable def rejection : SailM Bool := do
  let ed ← EDSCR_read ()
  if _get_EDSCR_Type_HDE ed == 0#1 then pure true
  else pure (!(← HaltingAllowed ()))

private theorem rejection_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (sec : SecurityEncodingValid s.regs) :
    rejection s = .ok (!allowed s.regs) (skipState (sites s.regs) s) := by
  have e : EDSCR_read () s = .ok (edscr s.regs) s := rfl
  have ha := allowed_run s el0 no32 sec
  by_cases hd : _get_EDSCR_Type_HDE (edscr s.regs) = 0#1 <;> cases hh : haltedAt s.regs <;>
    simp [rejection, allowed, hde, hd, hh, sites, e, ha, bind, EStateM.bind, pure_apply, skipState, List.foldl_append]

private noncomputable def halt : SailM Unit := do
  let bti ← HaveBTIExt ()
  if bti then SetBTypeCompatible true else pure ()
  __ArmCertEndOfDecode ()
  (Call.debug .haltInstruction).run

private noncomputable def model : SailM Unit := do
  if (← rejection) then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else halt

private theorem model_eq (imm : BitVec 16) :
    decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm = model := rfl

theorem prog_run (bti : Bool) (imm : BitVec 16) (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (sec : SecurityEncodingValid s.regs)
    (hb : featureAt s.regs .FEAT_BTI = bti) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm s = (prog bti).run s := by
  let u := skipState (sites s.regs) s
  have keep : u.regs = s.regs := securitySitesKeep _ _
  have allowedEq : allowed u.regs = allowed s.regs := congrArg allowed keep
  have reject : rejection s = .ok (!allowed s.regs) u := rejection_run s el0 no32 sec
  have mark : halt u = (markCompatible bti finish).run u := by
    apply markCompatible_run bti u _ finish (by rwa [keep]) (by rwa [keep]) (by rwa [keep])
    intro t
    exact (callBody_run (fun _ : Unit => .debug .haltInstruction) () t).symm
  have eod := EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit u
    (by rwa [keep]) (by rwa [keep]) (by rwa [keep]) rfl
  rw [model_eq, prog, Prog.run_skip]
  change model s = (Prog.test (fun t => allowed t.regs) (markCompatible bti finish)
    (EodCases.eodW bti undefinedExit)).run u
  cases ok : allowed s.regs
  · simp only [model, reject, ok, Bool.not_false, ↓reduceIte, bind, EStateM.bind, Prog.run_test,
      allowedEq, Bool.false_eq_true]
    exact eod
  · simp only [model, reject, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind,
      Prog.run_test, allowedEq]
    exact mark

end IsaWitness.Std.Forms.System.HaltControl
