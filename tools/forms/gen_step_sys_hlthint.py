#!/usr/bin/env python3
"""Generate FormsStep/SysHltHint.lean + Export + Release for Hlt and Hint (2 forms)."""
import os

ROOT = "/home/doug/fleet/rw/cycle-lanec"

def write(rel, content):
    p = os.path.join(ROOT, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(content)
    print(f"Wrote {p} ({len(content.splitlines())} lines)")

EXCLUDED = {
    (0, 6),
    (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 0), (2, 3), (2, 4), (2, 6),
    (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 0), (4, 2), (4, 4), (4, 6),
    (5, 0),
}

SPECIAL = {
    (0, 0): ("nop", "SystemHintOp_NOP"),
    (0, 1): ("nop", "SystemHintOp_YIELD"),
    (0, 2): ("call", "SystemHintOp_WFE"),
    (0, 3): ("call", "SystemHintOp_WFI"),
    (0, 4): ("nop", "SystemHintOp_SEV"),
    (0, 5): ("call", "SystemHintOp_SEVL"),
    (0, 7): ("see", '"XPACLRI"'),
    (1, 0): ("see", '"PACIA1716"'),
    (1, 2): ("see", '"PACIB1716"'),
    (2, 1): ("feat", ("HaveStatisticalProfiling", "FEAT_SPE", "SystemHintOp_PSB")),
    (2, 2): ("feat", ("HaveSelfHostedTrace", "FEAT_TRF", "SystemHintOp_TSB")),
    (3, 0): ("see", '"PACIAZ"'),
    (3, 1): ("see", '"PACIASP"'),
    (3, 2): ("see", '"PACIBZ"'),
    (3, 3): ("see", '"PACIBSP"'),
}

def gen_hint_case(crm, op2):
    if (crm, op2) in EXCLUDED:
        return "    · exact absurd hok (by decide)"
    b7 = crm * 8 + op2
    sw = f"have hsw : BitVec.setWidth 7 ({crm}#4 +++ {op2}#3) = {b7}#7 := by decide"
    if (crm, op2) in SPECIAL:
        tag, val = SPECIAL[(crm, op2)]
        if tag == "nop":
            return f"""    · {sw}
      unfold decode_hint_aarch64_instrs_system_hints
      refine (hReg.bind_okS hv).trans ?_
      rw [hsw]; dsimp only
      simp only [hintBody, hintKind, BitVec.toNat_ofNat, Nat.reduceMod,
        bind, Bind.bind, EStateM.bind, pure, EStateM.pure]
      exact hEod.eod_bind b _ _ u hu_b hu_n hu_a rfl"""
        elif tag == "call":
            return f"""    · {sw}
      unfold decode_hint_aarch64_instrs_system_hints
      refine (hReg.bind_okS hv).trans ?_
      rw [hsw]; dsimp only
      simp only [hintBody, hintKind, BitVec.toNat_ofNat, Nat.reduceMod,
        bind, Bind.bind, EStateM.bind, pure, EStateM.pure]
      exact hEod.eod_bind b _ _ u hu_b hu_n hu_a (exec_call_run .{val} u)"""
        elif tag == "see":
            return f"""    · {sw}
      unfold decode_hint_aarch64_instrs_system_hints
      refine (hReg.bind_okS hv).trans ?_
      rw [hsw]; dsimp only
      simp only [hintBody, hintKind, BitVec.toNat_ofNat, Nat.reduceMod,
        Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
        Nat.reduceAdd, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        bind, Bind.bind, EStateM.bind, pure, EStateM.pure, sailThrow, throw, EStateM.throw,
        hv]
      rfl"""
        elif tag == "feat":
            fn, feat, op = val
            return f"""    · {sw}
      unfold decode_hint_aarch64_instrs_system_hints
      refine (hReg.bind_okS hv).trans ?_
      rw [hsw]; dsimp only
      change ((do
        let w ← {fn} ()
        if (!w) = true then (do __ArmCertEndOfDecode (); EndOfInstruction ()) else pure ()
        pure SystemHintOp.{op}) >>= fun op => do
          __ArmCertEndOfDecode ()
          execute_aarch64_instrs_system_hints op) u =
        (hintBody b {crm}#4 {op2}#3).run u
      simp only [hintBody, hintKind, BitVec.toNat_ofNat, Nat.reduceMod,
        {fn}, prog_test_run, hReg.bump_regs]
      have hfm := hEnd.feature_run .{feat} u
      cases hf : featureAt u.regs .{feat}
      · rw [hf] at hfm
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : ((do
            let w ← IsFeatureImplemented .{feat}
            if (!w) = true then (do __ArmCertEndOfDecode (); EndOfInstruction ()) else pure ()
            pure SystemHintOp.{op}) >>= fun op => do
              __ArmCertEndOfDecode ()
              execute_aarch64_instrs_system_hints op) u =
          ((do
            (do __ArmCertEndOfDecode (); EndOfInstruction ())
            pure SystemHintOp.{op}) >>= fun op => do
              __ArmCertEndOfDecode ()
              execute_aarch64_instrs_system_hints op) u := by
          simp only [bind, Bind.bind, EStateM.bind, hfm, Bool.not_false, ↓reduceIte]
        rw [hstep]
        exact eod_endOfInstr_nest_run b .{op} _ u hu_b hu_n hu_a
      · rw [hf] at hfm
        simp only [↓reduceIte, bind, Bind.bind, EStateM.bind, hfm, Bool.not_true,
          Bool.false_eq_true, pure, EStateM.pure]
        exact hEod.eod_bind b _ _ u hu_b hu_n hu_a rfl"""
    else:
        lem = "eod_endOfInstr_nest_run" if crm == 1 else "eod_endOfInstr_pure_run"
        return f"""    · {sw}
      unfold decode_hint_aarch64_instrs_system_hints
      refine (hReg.bind_okS hv).trans ?_
      rw [hsw]; dsimp only
      simp only [hintBody, hintKind, BitVec.toNat_ofNat, Nat.reduceMod,
        Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
        Nat.reduceAdd, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.true_and, ↓reduceIte]
      exact {lem} b hv_op _ u hu_b hu_n hu_a"""

hint_cases_05 = []
for crm in range(6):
    lines = ["  · rcases bv3_cases op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl"]
    for op2 in range(8):
        lines.append(gen_hint_case(crm, op2))
    hint_cases_05.append("\n".join(lines))

hint_05_str = "\n".join(hint_cases_05)

MODEL_SRC = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.BranchKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0

/-!
# `ModelIface.Decode.FormsStep.SysHltHint`: Step lemmas for Hlt and Hint (2 forms)

Generated by `tools/forms/gen_step_sys_hlthint.py`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.Groups.BranchExcSys
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.BranchKit

namespace IsaWitness.ModelIface.Decode.FormsStep.SysHltHint

section
variable [hReg : ModelFacts.Model.Regime.Facts]
variable [hSimd : ModelFacts.Model.SimdAccess.Facts]
variable [hEnd : ModelFacts.Model.EndOfDecode.Facts]
variable [hEod : ModelFacts.Kit.EodCases.Facts]
variable [hAcc : ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]

private theorem decodePrefix_run (see : Int) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.decodePrefix see occs body).run s =
      (BtiStep.bumps occs body).run {{ s with regs := Register.SEE.set see s.regs }} := rfl

private theorem bumps_run_nil (body : Prog) (s : State) :
    (BtiStep.bumps [] body).run s = body.run s := rfl

private theorem bumps_run_cons (k : Nat) (ks : List Nat) (body : Prog) (s : State) :
    (BtiStep.bumps (k :: ks) body).run s = (BtiStep.bumps ks body).run (bumpState k s) := rfl

private theorem prog_skip_run (sites : Regs → List Nat) (rest : Prog) (s : State) :
    (Prog.skip sites rest).run s =
      (skipSites (sites s.regs) >>= fun _ => rest.run) s := rfl

private theorem skipSites_run (ls : List Nat) (s : State) :
    skipSites ls s = .ok () (BtiStep.bumpsState ls s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem bumpsState_regs (ls : List Nat) (s : State) :
    (BtiStep.bumpsState ls s).regs = s.regs := by
  induction ls generalizing s with
  | nil => rfl
  | cons k ks ih => exact (ih (bumpState k s)).trans (hReg.bump_regs k s)

private theorem skipState_eq (ls : List Nat) (s : State) :
    skipState ls s = BtiStep.bumpsState ls s := rfl

private theorem pstate_get (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl

/-! ## HLT (see 478) -/

def hltEdscr (r : Regs) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29
    (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)

def hltHde (r : Regs) : Bool := _get_EDSCR_Type_HDE (hltEdscr r) != 0#1

def hltLocked (r : Regs) : Bool :=
  featureAt r .FEAT_DoubleLock &&
    (_get_OSDLR_EL1_Type_DLK (Register.OSDLR_EL1.get r) == 1#1) &&
    (_get_DBGPRCR_EL1_Type_CORENPDRQ (Register.DBGPRCR_EL1.get r) == 0#1) && !haltedAt r

def hltLockSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_DoubleLock then
    if hasEL3 r then [490, 487, 488] else [487, 488]
  else []

def hltExternal (r : Regs) : Bool :=
  let dbgen := Register.DBGEN.get r == .Signal_High
  match Mem.security0 r with
  | .SS_NonSecure => dbgen
  | .SS_Secure => dbgen && (Register.SPIDEN.get r == .Signal_High)
  | .SS_Realm => featureAt r .FEAT_RME && dbgen && (Register.RLPIDEN.get r == .Signal_High)
  | .SS_Root => false

def hltSites (r : Regs) : List Nat :=
  if hltHde r && !haltedAt r then
    hltLockSites r ++ (if hltLocked r then [] else Mem.security0Sites r)
  else []

def hltHaltingAllowed (r : Regs) : Bool := !haltedAt r && !hltLocked r && hltExternal r

def hltAllowed (r : Regs) : Bool := hltHde r && hltHaltingAllowed r

def hltMarkCompat (bti : Bool) (body : Prog) : Prog :=
  if bti then
    .setRegs (fun _ => Register.BTypeCompatible.set true) [.field .BTypeCompatible] body
  else body

def hltFinish : Prog := .call (fun _ => .debug .haltInstruction) (fun _ => .done)

def hltUndef : Prog := .raise (fun _ => .Error_Undefined ())

def hltProg (bti : Bool) : Prog :=
  .skip hltSites (.test (fun s => hltAllowed s.regs) (hltMarkCompat bti hltFinish)
    (EodCases.eodW bti hltUndef))

private theorem security_not_root (r : Regs) : Mem.security0 r ≠ .SS_Root := by
  unfold Mem.security0
  repeat' split
  all_goals intro impossible; cases impossible

private theorem invasive_run (s : State) :
    (match Mem.security0 s.regs with
    | .SS_NonSecure => ExternalInvasiveDebugEnabled ()
    | .SS_Secure => ExternalSecureInvasiveDebugEnabled ()
    | .SS_Realm => ExternalRealmInvasiveDebugEnabled ()
    | .SS_Root => ExternalRootInvasiveDebugEnabled ()) s = .ok (hltExternal s.regs) s := by
  cases ss : Mem.security0 s.regs
  case SS_NonSecure => simp only [hltExternal, ss]; rfl
  case SS_Secure =>
    have hSecure : SecureOnlyImplementation () s = .ok true s := hReg.secureOnly_run s
    cases h3 : haveEL s.regs EL3 <;>
      cases db : s.regs.bank_Signal .DBGEN == .Signal_High <;>
      cases sp : s.regs.bank_Signal .SPIDEN == .Signal_High <;>
      simp [hltExternal, ss, ExternalSecureInvasiveDebugEnabled, ExternalInvasiveDebugEnabled,
        hSecure, hReg.haveEL_run, h3, db, sp, bind, Bind.bind, EStateM.bind, pure, EStateM.pure,
        PreSail.readReg_apply, Register.DBGEN, Register.SPIDEN, Regs.ref_Signal]
  case SS_Realm =>
    cases rme : featureAt s.regs .FEAT_RME <;>
      cases db : s.regs.bank_Signal .DBGEN == .Signal_High <;>
      simp [hltExternal, ss, ExternalRealmInvasiveDebugEnabled, ExternalInvasiveDebugEnabled,
        HaveRME, hEnd.feature_run, rme, db, bind, Bind.bind, EStateM.bind, pure, EStateM.pure,
        PreSail.readReg_apply, Register.DBGEN, Register.RLPIDEN, Regs.ref_Signal]
  case SS_Root => exact False.elim (security_not_root _ ss)

private theorem lock_run (s : State) (no32 : noAArch32Above s.regs) :
    DoubleLockStatus () s = .ok (hltLocked s.regs) (skipState (hltLockSites s.regs) s) := by
  have hEl : ELUsingAArch32 EL1 s =
      .ok false (skipState (if hasEL3 s.regs then [490, 487, 488] else [487, 488]) s) := by
    rw [hReg.elUsing_run EL1 s (by decide), hSimd.elUsingSites EL1 s no32 (by decide)]
    rfl
  have keep (ls : List Nat) : (skipState ls s).regs = s.regs := bumpsState_regs ls s
  cases enabled : featureAt s.regs .FEAT_DoubleLock
  · simp [DoubleLockStatus, HaveDoubleLock, hEnd.feature_run, enabled, hltLocked, hltLockSites,
      bind, Bind.bind, EStateM.bind, pure, EStateM.pure, skipState]
  · cases lock : _get_OSDLR_EL1_Type_DLK (s.regs.bank_BitVec_64 .OSDLR_EL1) == 1#1 <;>
      cases pwr : _get_DBGPRCR_EL1_Type_CORENPDRQ (s.regs.bank_BitVec_64 .DBGPRCR_EL1) == 0#1 <;>
      cases status : haltedAt s.regs <;>
      simp [DoubleLockStatus, HaveDoubleLock, hEnd.feature_run, enabled, hEl, hltLocked,
        hltLockSites, keep, lock, pwr, status, hEnd.halted_run, bind, Bind.bind, EStateM.bind,
        pure, EStateM.pure, PreSail.readReg_apply, Register.OSDLR_EL1, Register.DBGPRCR_EL1,
        Regs.ref_BitVec_64]

private theorem allowed_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (sec : SecurityEncodingValid s.regs) :
    HaltingAllowed () s =
      .ok (hltHaltingAllowed s.regs)
        (skipState (if haltedAt s.regs then [] else
          hltLockSites s.regs ++ (if hltLocked s.regs then [] else Mem.security0Sites s.regs)) s) := by
  cases hs : haltedAt s.regs
  · let u := skipState (hltLockSites s.regs) s
    have keep : u.regs = s.regs := bumpsState_regs _ s
    have cur : CurrentSecurityState () u =
        .ok (Mem.security0 s.regs) (skipState (Mem.security0Sites s.regs) u) := by
      unfold CurrentSecurityState
      simp only [bind, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get]
      rw [hAcc.securityStateAtEL_run' _ (by rwa [keep]) _ (by rwa [keep]) (by rwa [keep]), keep]
    have hl : DoubleLockStatus () s = .ok (hltLocked s.regs) u := lock_run s no32
    have inv := invasive_run (skipState (Mem.security0Sites s.regs) u)
    rw [skipState_eq, bumpsState_regs, keep] at inv
    cases hlock : hltLocked s.regs <;>
      simp only [HaltingAllowed, hEnd.halted_run, hs, hl, hlock, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, ↓reduceIte,
        pure, EStateM.pure, hltHaltingAllowed, bind, Bind.bind, EStateM.bind, cur, List.append_nil]
    · cases ss : Mem.security0 s.regs <;> simp only [ss] at inv ⊢
      all_goals simpa only [skipState, BtiStep.bumpsState, List.foldl_append, u] using inv
    · rfl
  · simp [HaltingAllowed, hEnd.halted_run, hs, hltHaltingAllowed, bind, Bind.bind, EStateM.bind,
      pure, EStateM.pure, skipState]

private noncomputable def hltRejection : SailM Bool := do
  let ed ← EDSCR_read ()
  if _get_EDSCR_Type_HDE ed == 0#1 then pure true
  else pure (!(← HaltingAllowed ()))

private theorem rejection_run (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (sec : SecurityEncodingValid s.regs) :
    hltRejection s = .ok (!hltAllowed s.regs) (skipState (hltSites s.regs) s) := by
  have e : EDSCR_read () s = .ok (hltEdscr s.regs) s := rfl
  have ha := allowed_run s el0 no32 sec
  by_cases hd : _get_EDSCR_Type_HDE (hltEdscr s.regs) = 0#1 <;> cases hh : haltedAt s.regs <;>
    simp [hltRejection, hltAllowed, hltHde, hd, hh, hltSites, e, ha, bind, Bind.bind, EStateM.bind,
      pure, EStateM.pure, skipState, List.foldl_append]

private theorem hltFinish_run (u : State) :
    (Call.debug .haltInstruction).run u = hltFinish.run u := by
  unfold hltFinish Prog.run
  simp only [bind, Bind.bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  generalize (Call.debug .haltInstruction).run u = r
  cases r with
  | ok v _ => cases v; rfl
  | error _ _ => rfl

private theorem hltProg_run (bti : Bool) (imm : BitVec 16) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (sec : SecurityEncodingValid s.regs) (hb : featureAt s.regs .FEAT_BTI = bti)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm s = (hltProg bti).run s := by
  let u := BtiStep.bumpsState (hltSites s.regs) s
  have keep : u.regs = s.regs := bumpsState_regs _ _
  have hrej : hltRejection s = .ok (!hltAllowed s.regs) u := rejection_run s el0 no32 sec
  have hdec : decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm s =
      (do
        if (← hltRejection) then
          __ArmCertEndOfDecode ()
          sailThrow (.Error_Undefined ())
        else
          let b ← HaveBTIExt ()
          if b then SetBTypeCompatible true else pure ()
          __ArmCertEndOfDecode ()
          (Call.debug .haltInstruction).run) s := rfl
  rw [hdec]
  simp only [hltProg, prog_skip_run, skipSites_run, bind, Bind.bind, EStateM.bind, hrej,
    prog_test_run, keep, bumpsState_regs]
  cases ha : hltAllowed s.regs
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact hEod.eod_bind bti (sailThrow (.Error_Undefined ())) hltUndef u
      (by rw [keep]; exact hb) (by rw [keep]; exact nrw) (by rw [keep]; exact aa64) rfl
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HaveBTIExt]
    refine (hReg.bind_okS (hEnd.feature_run .FEAT_BTI u)).trans ?_
    simp only [keep, hb]
    cases bti
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hltMarkCompat]
      exact hEod.eod_bind false (Call.debug .haltInstruction).run hltFinish u
        (by rw [keep]; exact hb) (by rw [keep]; exact nrw) (by rw [keep]; exact aa64)
        (hltFinish_run u)
    · simp only [↓reduceIte, SetBTypeCompatible, PreSail.writeReg_apply, hltMarkCompat,
        Prog.run, bind, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        set, MonadStateOf.set, EStateM.set]
      let u' := {{ u with regs := Register.BTypeCompatible.set true u.regs }}
      have heod := hEod.eod_bind true (Call.debug .haltInstruction).run hltFinish u'
        (by simp only [u', featureAt, keep]; exact hb)
        (by simp only [u', keep]; exact nrw)
        (by simp only [u', featureAt, keep]; exact aa64) (hltFinish_run u')
      refine heod.trans ?_
      simp only [EodCases.eodW, btiFault, prog_test_run, u', Register.BTypeCompatible, Regs.ref_Bool,
        Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Prog.run, bind, Bind.bind, EStateM.bind,
        get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set]
      rfl

theorem step_hlt {{real : Type}} [Sail.SailReal real]
    (imm16 : BitVec 16) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .hlt_aarch64_instrs_system_exceptions_debug_halt s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (1698#11 +++ imm16 +++ 0#5) &&& 0xFFE0001F#32 = 0xD4400000#32) :
    (__DecodeA64 (real := real) pc (1698#11 +++ imm16 +++ 0#5) : SailM Unit) s =
    (BtiStep.decodePrefix 478 [] (hltProg b)).run s := by
  rw [decodeCertified_branchExcSys pc s 478 _ hmask (by decide) (by decide) ready.seeLt
        [] (fun _ h => by cases h) (by decide) rfl,
      decodePrefix_run, bumps_run_nil]
  dsimp only
  let t := {{ s with regs := Register.SEE.set 478 s.regs }}
  exact hltProg_run b _ t ready.el0 ready.noAArch32Above ready.securityEncoding
    hb ready.aarch64 ready.aa64el0

/-! ## HINT (see 104) -/

inductive HintKind where
  | nop
  | call (op : SystemHintOp)
  | feat (f : Feature)
  | see (name : String)
  | unalloc

def hintKind (crm : BitVec 4) (op2 : BitVec 3) : HintKind :=
  match crm.toNat, op2.toNat with
  | 0, 0 => .nop
  | 0, 1 => .nop
  | 0, 2 => .call .SystemHintOp_WFE
  | 0, 3 => .call .SystemHintOp_WFI
  | 0, 4 => .nop
  | 0, 5 => .call .SystemHintOp_SEVL
  | 0, 7 => .see "XPACLRI"
  | 1, 0 => .see "PACIA1716"
  | 1, 2 => .see "PACIB1716"
  | 2, 1 => .feat .FEAT_SPE
  | 2, 2 => .feat .FEAT_TRF
  | 3, 0 => .see "PACIAZ"
  | 3, 1 => .see "PACIASP"
  | 3, 2 => .see "PACIBZ"
  | 3, 3 => .see "PACIBSP"
  | _, _ => .unalloc

def hintSkipped : Prog := .raise (fun _ => .Error_ExceptionTaken ())

def hintCallP (op : SystemHintOp) : Prog := .call (fun _ => .userSys (.hint op)) (fun _ => .done)

def hintBody (bti : Bool) (crm : BitVec 4) (op2 : BitVec 3) : Prog :=
  match hintKind crm op2 with
  | .nop => EodCases.eodW bti .done
  | .call op => EodCases.eodW bti (hintCallP op)
  | .feat f => .test (fun s => featureAt s.regs f)
      (EodCases.eodW bti .done) (EodCases.eodW bti hintSkipped)
  | .see n => .raise (fun _ => .Error_See n)
  | .unalloc => EodCases.eodW bti hintSkipped

private theorem fld_hint (crm : BitVec 4) (op2 : BitVec 3) :
    let w := 872498#20 +++ crm +++ op2 +++ 31#5
    fld w 5 3 = op2 ∧ fld w 8 4 = crm := by
  simp only [fld_eq]; refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | _ | _ | i <;>
      first | omega | (simp (config := {{decide := true}}))
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | _ | _ | _ | i <;>
      first | omega | (simp (config := {{decide := true}}))

private theorem bump_hint_run (s : State) :
    ∃ v, (do undefined_SystemHintOp (← PreSail.occLabel 4018) ()) s =
      .ok v (bumpState 4018 s) :=
  ⟨_, by simp only [undefined_SystemHintOp, internal_pick_at, PreSail.internal_pick_at,
    PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.chooseAt,
    bind, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, bumpState]; rfl⟩

private theorem exec_nop_run (op : SystemHintOp) (s : State)
    (h : op = .SystemHintOp_NOP ∨ op = .SystemHintOp_YIELD ∨ op = .SystemHintOp_SEV ∨
      op = .SystemHintOp_PSB ∨ op = .SystemHintOp_TSB := by decide) :
    execute_aarch64_instrs_system_hints op s = Prog.done.run s := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem exec_call_run (op : SystemHintOp) (s : State) :
    execute_aarch64_instrs_system_hints op s = (hintCallP op).run s := by
  unfold hintCallP Prog.run
  simp only [bind, Bind.bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, Call.run, UserSysOp.run]
  generalize execute_aarch64_instrs_system_hints op s = r
  cases r with
  | ok v _ => cases v; rfl
  | error _ _ => rfl

private theorem eod_endOfInstr_run (b : Bool) (k : Unit → SailM Unit) (u : State)
    (hb : featureAt u.regs .FEAT_BTI = b) (nrw : u.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt u.regs .FEAT_AA64EL0 = true) :
    ((do __ArmCertEndOfDecode (); EndOfInstruction ()) >>= k) u =
      (EodCases.eodW b hintSkipped).run u := by
  have h1 : ((do __ArmCertEndOfDecode (); EndOfInstruction ()) >>= k) u =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction () >>= k) u := by
    simp only [bind, Bind.bind, EStateM.bind]
    cases __ArmCertEndOfDecode () u <;> rfl
  rw [h1]
  exact hEod.eod_bind b _ _ u hb nrw aa64 rfl

private theorem eod_endOfInstr_pure_run (b : Bool) (v : SystemHintOp)
    (k : SystemHintOp → SailM Unit) (u : State)
    (hb : featureAt u.regs .FEAT_BTI = b) (nrw : u.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt u.regs .FEAT_AA64EL0 = true) :
    ((do __ArmCertEndOfDecode (); EndOfInstruction (); pure v) >>= k) u =
      (EodCases.eodW b hintSkipped).run u := by
  have h1 : ((do __ArmCertEndOfDecode (); EndOfInstruction (); pure v) >>= k) u =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => (do EndOfInstruction (); pure v) >>= k) u := by
    simp only [bind, Bind.bind, EStateM.bind]
    cases __ArmCertEndOfDecode () u <;> rfl
  rw [h1]
  exact hEod.eod_bind b _ _ u hb nrw aa64 rfl

private theorem eod_endOfInstr_nest_run (b : Bool) (v : SystemHintOp)
    (k : SystemHintOp → SailM Unit) (u : State)
    (hb : featureAt u.regs .FEAT_BTI = b) (nrw : u.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt u.regs .FEAT_AA64EL0 = true) :
    ((do (do __ArmCertEndOfDecode (); EndOfInstruction ()); pure v) >>= k) u =
      (EodCases.eodW b hintSkipped).run u := by
  have h1 : ((do (do __ArmCertEndOfDecode (); EndOfInstruction ()); pure v) >>= k) u =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => (do EndOfInstruction (); pure v) >>= k) u := by
    simp only [bind, Bind.bind, EStateM.bind]
    cases __ArmCertEndOfDecode () u <;> rfl
  rw [h1]
  exact hEod.eod_bind b _ _ u hb nrw aa64 rfl

private theorem hint_ge6_hb7 (crm : BitVec 4) (op2 : BitVec 3) (hge : 6 ≤ crm.toNat) :
    48 ≤ (BitVec.setWidth 7 (crm +++ op2)).toNat := by
  revert crm op2 hge; decide

private theorem hint_ge6_ext (crm : BitVec 4) (op2 : BitVec 3) :
    Sail.BitVec.castWidth (m := 4)
      (Sail.BitVec.extractLsb (BitVec.setWidth 7 (crm +++ op2)) 6 3) = crm := by
  revert crm op2; decide

private theorem hint_ge6_ne (crm : BitVec 4) (hge : 6 ≤ crm.toNat) :
    (crm == 1#4) = false ∧ (crm == 3#4) = false ∧ (crm == 4#4) = false := by
  revert crm hge; decide

private def hintExcluded : List Guard :=
  [ .both (.slice 10 22 3489992#22) (.both (.slice 6 3 6#3) (.slice 0 5 31#5)),
    .both (.slice 10 22 3489992#22) (.both (.slice 6 3 7#3) (.slice 0 5 31#5)),
    .both (.slice 8 24 13959972#24) (.slice 0 6 31#6),
    .slice 0 32 3573753119#32,
    .slice 0 32 3573752543#32,
    .slice 0 32 3573752479#32,
    .slice 0 32 3573752031#32,
    .slice 0 32 3573752351#32,
    .slice 0 32 3573752447#32 ]

private theorem hint_rejects (crm : BitVec 4) (op2 : BitVec 3)
    (hok : Form.hint_aarch64_instrs_system_hints.reserved.all
      (fun c => (872498#20 +++ crm +++ op2 +++ 31#5) &&& c.1 != c.2) = true) :
    Rejects (872498#20 +++ crm +++ op2 +++ 31#5) hintExcluded := by
  have hall : ∀ (c : BitVec 4) (o : BitVec 3),
      Form.hint_aarch64_instrs_system_hints.reserved.all
        (fun x => (872498#20 +++ c +++ o +++ 31#5) &&& x.1 != x.2) = true →
      hintExcluded.all (fun g => !g.test (872498#20 +++ c +++ o +++ 31#5)) = true := by
    decide
  intro g hg
  have h1 := List.all_eq_true.mp (hall crm op2 hok) g hg
  simpa using h1

private theorem bv3_cases (c : BitVec 3) :
    c = 0#3 ∨ c = 1#3 ∨ c = 2#3 ∨ c = 3#3 ∨ c = 4#3 ∨ c = 5#3 ∨ c = 6#3 ∨ c = 7#3 := by
  revert c; decide

private theorem bv4_split (c : BitVec 4) :
    c = 0#4 ∨ c = 1#4 ∨ c = 2#4 ∨ c = 3#4 ∨ c = 4#4 ∨ c = 5#4 ∨ 6 ≤ c.toNat := by
  revert c; decide

private theorem decode_hint_ge6 (crm : BitVec 4) (op2 : BitVec 3) (hge : 6 ≤ crm.toNat)
    (b : Bool) (t : State)
    (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true) :
    decode_hint_aarch64_instrs_system_hints op2 crm t =
      (hintBody b crm op2).run (bumpState 4018 t) := by
  have hkind : hintKind crm op2 = .unalloc := by
    unfold hintKind
    split <;> first | rfl | omega
  have hb7 := hint_ge6_hb7 crm op2 hge
  have hext := hint_ge6_ext crm op2
  have ⟨hne1, hne3, hne4⟩ := hint_ge6_ne crm hge
  let u := bumpState 4018 t
  have hu_b : featureAt u.regs .FEAT_BTI = b := by
    simp only [u, featureAt, hReg.bump_regs]; exact hb
  have hu_n : u.regs.PSTATE.nRW = 0#1 := by simp only [u, hReg.bump_regs]; exact nrw
  have hu_a : featureAt u.regs .FEAT_AA64EL0 = true := by
    simp only [u, featureAt, hReg.bump_regs]; exact aa64
  obtain ⟨hv_op, hv⟩ := bump_hint_run t
  unfold decode_hint_aarch64_instrs_system_hints
  refine (hReg.bind_okS hv).trans ?_
  simp only [hintBody, hkind]
  generalize hb7_eq : BitVec.setWidth 7 (crm +++ op2) = b7 at hb7 hext ⊢
  have hlt (k : Nat) (hk : k < 48) : b7 ≠ BitVec.ofNat 7 k := by
    intro h; subst h; simp at hb7; omega
  split
  · exact absurd rfl (hlt 0 (by omega))
  · exact absurd rfl (hlt 1 (by omega))
  · exact absurd rfl (hlt 2 (by omega))
  · exact absurd rfl (hlt 3 (by omega))
  · exact absurd rfl (hlt 4 (by omega))
  · exact absurd rfl (hlt 5 (by omega))
  · exact absurd rfl (hlt 6 (by omega))
  · exact absurd rfl (hlt 7 (by omega))
  · simp only [hext, hne1, Bool.false_eq_true, ↓reduceIte]
    split
    · exact absurd rfl (hlt 16 (by omega))
    · exact absurd rfl (hlt 17 (by omega))
    · exact absurd rfl (hlt 18 (by omega))
    · exact absurd rfl (hlt 19 (by omega))
    · exact absurd rfl (hlt 20 (by omega))
    · exact absurd rfl (hlt 22 (by omega))
    · simp only [hext, hne3, hne4, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      split
      · exact absurd rfl (hlt 40 (by omega))
      · exact eod_endOfInstr_pure_run b hv_op _ u hu_b hu_n hu_a

theorem step_hint {{real : Type}} [Sail.SailReal real]
    (crm : BitVec 4) (op2 : BitVec 3) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .hint_aarch64_instrs_system_hints s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (872498#20 +++ crm +++ op2 +++ 31#5) &&& 0xFFFFF01F#32 = 0xD503201F#32)
    (hok : Form.hint_aarch64_instrs_system_hints.reserved.all
      (fun c => (872498#20 +++ crm +++ op2 +++ 31#5) &&& c.1 != c.2) = true) :
    (__DecodeA64 (real := real) pc (872498#20 +++ crm +++ op2 +++ 31#5) : SailM Unit) s =
    (BtiStep.decodePrefix 104 [4018] (hintBody b crm op2)).run s := by
  have ⟨hop2, hcrm⟩ := fld_hint crm op2
  rw [decodeCertified_branchExcSys pc s 104 _ hmask (by decide) (by decide) ready.seeLt
        hintExcluded (hint_rejects crm op2 hok) (by decide) rfl,
      hop2, hcrm, decodePrefix_run, bumps_run_cons, bumps_run_nil]
  dsimp only
  let t := {{ s with regs := Register.SEE.set 104 s.regs }}
  let u := bumpState 4018 t
  have hu_b : featureAt u.regs .FEAT_BTI = b := by
    simp only [u, t, featureAt, hReg.bump_regs]; exact hb
  have hu_n : u.regs.PSTATE.nRW = 0#1 := by simp only [u, t, hReg.bump_regs]; exact ready.aarch64
  have hu_a : featureAt u.regs .FEAT_AA64EL0 = true := by
    simp only [u, t, featureAt, hReg.bump_regs]; exact ready.aa64el0
  obtain ⟨hv_op, hv⟩ := bump_hint_run t
  rcases bv4_split crm with rfl | rfl | rfl | rfl | rfl | rfl | hge
{hint_05_str}
  · exact decode_hint_ge6 crm op2 hge b t hb ready.aarch64 ready.aa64el0

end
end IsaWitness.ModelIface.Decode.FormsStep.SysHltHint
"""

EXPORT_SRC = """/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SysHltHint

@[expose] public section
namespace IsaWitness.Export.FormsStep.SysHltHint

abbrev step_hlt := @IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.step_hlt
abbrev step_hint := @IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.step_hint

end IsaWitness.Export.FormsStep.SysHltHint
"""

RELEASE_SRC = """/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSysHltHint
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# `Release.FormsStep.SysHltHint`: `FormData.Step` for Hlt and Hint (2 forms)

Generated by `tools/forms/gen_step_sys_hlthint.py`.
-/

set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.SysHltHint
open IsaWitness.Forms.Impl
open IsaWitness.Export.FormsStep.SysHltHint

private theorem eod_cases_split {F : Type} {prog : Bool → F → IsaWitness.Std.Prog}
    {see : Int} {occs : List Nat} {c : IsaWitness.Std.Case F}
    {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ EodCases.cases prog see occs) (hctx : c.ctx.Holds r) :
    (c = EodCases.caseB prog see occs false ∧ IsaWitness.Std.featureAt r .FEAT_BTI = false) ∨
    (c = EodCases.caseB prog see occs true ∧ IsaWitness.Std.featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · right; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  cases hc

private theorem hltProg_eq (b : Bool) :
    IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hltProg b =
      Forms.System.HaltControl.prog b := by
  cases b <;> (
    unfold IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hltProg
      IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hltMarkCompat
      Forms.System.HaltControl.prog Forms.System.markCompatible
    rfl)

private theorem hintBody_eq (b : Bool) (x : Forms.System.Hint.Fields) :
    IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hintBody b x.CRm x.op2 =
      Forms.System.Hint.body b x := by
  unfold IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hintBody Forms.System.Hint.body
    IsaWitness.ModelIface.Decode.FormsStep.SysHltHint.hintKind Forms.System.Hint.kind
  generalize x.CRm.toNat = a
  generalize x.op2.toNat = k
  rcases a with _ | _ | _ | _ | a <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

public theorem step_hlt_form : Forms.System.Hlt.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases eod_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_hlt x.imm16 pc s _ ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x)
    rw [hltProg_eq] at h; exact h)

public theorem step_hint_form : Forms.System.Hint.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases eod_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_hint x.CRm x.op2 pc s _ ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) x.ok
    rw [hintBody_eq _ x] at h; exact h)

end IsaWitness.Release.FormsStep.SysHltHint
"""

REL_EXPORT_SRC = """/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.SysHltHint

@[expose] public section
namespace IsaWitness.Release.Export.FormsStep.SysHltHint

abbrev step_hlt := @IsaWitness.Release.FormsStep.SysHltHint.step_hlt_form
abbrev step_hint := @IsaWitness.Release.FormsStep.SysHltHint.step_hint_form

end IsaWitness.Release.Export.FormsStep.SysHltHint
"""

write("IsaWitness/ModelIface/Decode/FormsStep/SysHltHint.lean", MODEL_SRC)
write("IsaWitness/ModelIface/Decode/Export/FormsStepSysHltHint.lean", EXPORT_SRC)
write("IsaWitness/Release/FormsStep/SysHltHint.lean", RELEASE_SRC)
write("IsaWitness/Release/Export/FormsStepSysHltHint.lean", REL_EXPORT_SRC)
