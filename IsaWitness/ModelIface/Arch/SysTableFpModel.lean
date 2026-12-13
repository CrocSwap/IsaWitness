/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableFpModel.Defs
import IsaWitness.ModelIface.Arch.SysTableFpModel.Defs
public import IsaWitness.ModelIface.Arch.SysTableFgt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Exact EL0 FP system-register control and value model equations. -/
-- CORE: preserve the oracle state after each control query and bind the actual system-access
-- syndrome.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess ArmFull.exception

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem fpQueryState_regs (s : State) (n : Nat) : (fpQueryState s n).regs = s.regs :=
  skipState_regs _ _

private theorem fpSkip_succ (s : State) (n : Nat) :
    skipState (el2Sites s.regs) (fpQueryState s n) = fpQueryState s (n + 1) := by
  have h (xs : List Nat) (n : Nat) :
      xs ++ (List.replicate n xs).flatten = (List.replicate n xs).flatten ++ xs := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using
        (congrArg (fun l : List Nat => xs ++ l) ih)
  change List.foldl (fun st k => bumpState k st)
    (List.foldl (fun st k => bumpState k st) s (fpQuerySites s.regs n)) (el2Sites s.regs) = _
  rw [← List.foldl_append]
  simp only [fpQueryState, fpQuerySites, Nat.succ_eq_add_one, List.replicate_succ,
      List.flatten_cons, skipState]
  rw [h]

theorem fpQueryStep (s : State) (n : Nat)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EL2Enabled () (fpQueryState s n) = .ok (el2At s.regs) (fpQueryState s (n+1)) := by
  have h := fpQueryState_regs s n
  rw [el2Query_run _ (by rwa [h]) (by rwa [h]), h]
  change EStateM.Result.ok _ (skipState (el2Sites s.regs) (fpQueryState s n)) = _
  rw [fpSkip_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem fpSddPriority (s : State) :
    __IMPDEF_boolean "EL3 trap priority when SDD == '1'" s = .ok false s := by
  simp only [__IMPDEF_boolean, ImpDefBool, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem fpGateRaw_run (s : State) (pass : SailM Unit) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    fpGateRaw pass s =
      let (n, gate) := fpGateAt s.regs
      let u := fpQueryState s n
      match gate with
      | .pass => pass u
      | .trap el ec => AArch64_SystemAccessTrap el ec u
      | .undefined => .error (.User (.Error_Undefined ())) u := by
  have h0 : EL2Enabled () s = .ok (el2At s.regs) (fpQueryState s 1) := fpQueryStep s 0 h32 h64
  have h1 := fpQueryStep s 1 h32 h64
  have h2 := fpQueryStep s 2 h32 h64
  have h3 := fpQueryStep s 3 h32 h64
  have hH (n : Nat) : Halted () (fpQueryState s n) = .ok (haltedAt s.regs) (fpQueryState s n) := by
    rw [halted_run, fpQueryState_regs]
  have hEL (n : Nat) : HaveEL EL3 (fpQueryState s n) = .ok (hasEL3 s.regs) (fpQueryState s n) := by
    rw [Regime.haveEL_run, fpQueryState_regs, haveEL3_eq _ h32]
  have hEL0 : HaveEL EL3 s = .ok (hasEL3 s.regs) s := hEL 0
  have he : (Register.PSTATE.get s.regs).EL = EL0 := hel
  have he0 : fpQueryState s 0 = s := rfl
  simp only [fpGateRaw, EDSCR_read, Bind.bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg_apply, he, beq_self_eq_true, ↓reduceIte, halted_run, hEL0, fpSddPriority]
  cases hh : haltedAt s.regs <;>
    cases hel2 : el2At s.regs <;>
    simp [h0, h1, h2, h3, hH, hEL, hEL0, hh, hel2,
      EStateM.bind, EStateM.pure, PreSail.readReg_apply, fpSddPriority,
      sail_ite_apply, fpQueryState_regs, fpEdscr, fpGateAt,
      fpTrap1, fpTrap2a, fpTrap2b, fpTrap2c, fpTrap3, hostBits]
  all_goals repeat' (first | rfl | (split <;> simp_all))

open IsaWitness.Std.Forms.AddSubShift

theorem fpReadExact (t : BitVec 5) (s : State) (get : Regs → BitVec 64) (body : BitVec 2 → SailM
    Unit)
    (op0 op1 n m op2 : Int)
    (hel : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hbody : ∀ el u, u.regs.PSTATE.EL = EL0 →
      body el u = fpGateRaw (fun w => X_set t.toNat 64 (get w.regs) w) u) :
    rawRead t body (currentELTail op0 op1 n m op2 t) s =
      fpResolved (fpGateAt s.regs).2 (fpReadSites s.regs) s
        { (skipState (fpReadSites s.regs) s) with regs := writeX64 t (get s.regs) s.regs } := by
  rw [rawRead_run]
  let u := skipState [2895, 2896] s
  have hu : u.regs = s.regs := rfl
  have hEl : u.regs.PSTATE.EL = EL0 := hel
  have hb := hbody s.regs.PSTATE.EL u hEl
  have hq := fpGateRaw_run u (fun w => X_set t.toNat 64 (get w.regs) w) hEl h32 aa64
  simp only [Bind.bind, EStateM.bind]
  dsimp only [u] at hb hq
  rw [hb, hq, show (skipState [2895, 2896] s).regs = s.regs from rfl]
  cases hp : fpGateAt s.regs with
  | mk num gate =>
    cases gate with
    | pass =>
      simp only [hp, fpResolved, fpReadSites, Prod.fst, fpQueryState, skipState_regs, xSetSpec,
          skipState_append]
      apply currentELTail_el0
      change (writeX64 t (get s.regs) s.regs).PSTATE.EL = EL0
      rw [xSet_preservesEL]
      exact hel
    | undefined =>
      simp only [hp, fpResolved, fpReadSites, fpQueryState, skipState_append, skipState_regs,
          Prog.run_skip, Prog.run_raise]
    | trap el ec =>
      simp only [hp, fpResolved, fpReadSites, fpQueryState, skipState_append, skipState_regs,
          trapProg_run]
      cases hx : AArch64_SystemAccessTrap el ec (skipState (fpQuerySites s.regs num) u) with
      | ok v w => exact (Exception.Never.systemAccessTrap _ _ _ v w hx).elim
      | error e w => rfl

theorem fpWriteExact (t : BitVec 5) (s : State) (put : BitVec 64 → Regs → Regs) (body : BitVec 2 →
    SailM Unit)
    (hel : s.regs.PSTATE.EL = EL0) (nrw : s.regs.PSTATE.nRW = 0#1)
    (h32 : Regime.noAArch32Above s.regs) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hp : PmuCountersWellFormed s.regs)
    (hbody : ∀ el u, u.regs.PSTATE.EL = EL0 →
      body el u = fpGateRaw (fpWriteAction t put) u) :
    rawWrite t body s =
      fpResolved (fpGateAt s.regs).2 (fpWriteSites s.regs) s
        { (skipState (fpWriteSites s.regs) s) with regs := put (rd64 t s.regs) s.regs } := by
  obtain ⟨mask, hm⟩ := pmuMask_run (bumpState 2897 s) hel nrw h32 aa64 hp
  rw [rawWrite_run _ _ _ (pmuMaskSites s.regs) mask hm]
  let u := skipState (writeSites s.regs) s
  have hu : u.regs = s.regs := skipState_regs _ _
  have hEl : u.regs.PSTATE.EL = EL0 := by rwa [hu]
  have h32' : Regime.noAArch32Above u.regs := by rwa [hu]
  have h64' : featureAt u.regs .FEAT_AA64EL0 = true := by rwa [hu]
  change body s.regs.PSTATE.EL u = _
  rw [hbody _ _ hEl, fpGateRaw_run u (fpWriteAction t put) hEl h32' h64', hu]
  cases hh : fpGateAt s.regs with
  | mk n gate =>
    cases gate <;>
      simp [hh, fpResolved, fpWriteAction, fpWriteSites, fpQueryState, skipState_append,
          skipState_regs, trapProg_run, u]


private theorem fpRaz : __IMPDEF_boolean "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ" = pure false := rfl

private theorem fpInv : __IMPDEF_boolean
    "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" = pure true := rfl

private theorem fpDz : __IMPDEF_boolean
    "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" = pure true := rfl

private theorem fpOvf : __IMPDEF_boolean
    "IMPLEMENTED_trapping of Overflow floating-point exceptions" = pure true := rfl

private theorem fpUnd : __IMPDEF_boolean
    "IMPLEMENTED_trapping of Underflow floating-point exceptions" = pure true := rfl

private theorem fpIx : __IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions"
    = pure true := rfl

private theorem fpId : __IMPDEF_boolean
    "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" = pure true := rfl

theorem fpcr_get (v : BitVec 64) (s : State) :
    __get_FPCR v s = .ok (fpcrReadValue v) s := by
  simp only [__get_FPCR, fpRaz, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, fpcrReadValue, Mk_FPCR_Type]
  rfl

theorem fpcr_set (v : BitVec 64) (s : State) :
    __set_FPCR v s = .ok () { s with regs := fpcrPut v s.regs } := by
  simp only [__set_FPCR, fpRaz, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
    Bool.not_true, Bool.not_false, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_true,
        bind_assoc]
  simp only [fpcrPut, fpcrWriteValue, Bind.bind, EStateM.bind,
    PreSail.writeReg_apply, PreSail.readReg_apply, Register.FPCR, RegisterRef.get, RegisterRef.set]


end
end IsaWitness.Std.SysTable
