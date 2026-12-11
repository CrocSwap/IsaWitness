/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.ReadyBtiStep
import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

/-! Live key selection and trap controls for the PACIA and PACIB Sail signing actions. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2900000
set_option linter.unusedSimpArgs false

def pacEL0Key (keyA : Bool) (x y : BitVec 64) : SailM (BitVec 64) :=
  if keyA then AddPACIA x y else AddPACIB x y

private theorem hostHcrBits (r : Regs) (host : hostAt r = true) :
    _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 ∧
      _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) = 1#1 := by
  have bits : hostBits r = true := (Bool.and_eq_true_iff.mp host).2
  let tge := _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r)
  let e2h := _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r)
  change ((e2h +++ tge) == 3#2) = true at bits
  rcases BitVec.eq_zero_or_eq_one tge with t0 | t1 <;>
    rcases BitVec.eq_zero_or_eq_one e2h with e0 | e1 <;>
    simp_all (config := {decide := true}) only [BitVec.reduceBEq, reduceCtorEq]
  exact ⟨t1, e1⟩

private theorem undefPriority_notHalted (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndefPriority () s = .ok false s := by
  simp only [EL3SDDUndefPriority, IsaWitness.Std.halted_run, running, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, EStateM.bind, pure, EStateM.pure]

private theorem undef_notHalted (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndef () s = .ok false s := by
  simp only [EL3SDDUndef, IsaWitness.Std.halted_run, running, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, EStateM.bind, pure, EStateM.pure]

private def pacPrefixA : SailM (BitVec 128 × BitVec 1 × Bool × Bool) := do
  let TrapEL2 ← (( do (undefined_bool_at (← occLabel 1299) ()) ) : SailM Bool )
  let TrapEL3 ← (( do (undefined_bool_at (← occLabel 1300) ()) ) : SailM Bool )
  let Enable ← (( do (undefined_bitvector_at (← occLabel 1301) 1) ) : SailM (BitVec 1) )
  let w__0 ← (( do readReg Register.APIAKeyHi_EL1 ) : SailM (BitVec 64) )
  let w__1 ← (( do readReg Register.APIAKeyLo_EL1 ) : SailM (BitVec 64) )
  let APIAKey_EL1 : (BitVec 128) :=
    ((Sail.BitVec.extractLsb w__0 63 0) +++ (Sail.BitVec.extractLsb w__1 63 0))
  let w__2 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let questionMark := w__2.EL
  let (Enable, TrapEL2, TrapEL3) ← (( do
    if ((questionMark == EL0) : Bool)
    then
      (do
        let w__3 ← (( do (S1TranslationRegime__1 ()) ) : SailM (BitVec 2) )
        let IsEL1Regime : Bool := (w__3 == EL1)
        let w__6 ← (( do
          if (IsEL1Regime : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
              (pure ((_get_SCTLR_EL1_Type_EnIA w__4))))
          else
            (do
              let w__5 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
              (pure ((_get_SCTLR_EL2_Type_EnIA w__5)))) ) : SailM (BitVec 1) )
        let Enable := (w__6 : (BitVec 1))
        let w__13 ← (( do
          if ((← do
               if ((← do
                    (EL2Enabled ())) : Bool)
               then
                 (do
                   let w__8 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_API w__8) == 0#1) : Bool))))
               else (pure false)) : Bool)
          then
            (do
              if ((← do
                   let w__10 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_TGE w__10) == 0#1) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__11 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_E2H w__11) == 0#1) : Bool)))))
          else (pure false) ) : SailM Bool )
        let TrapEL2 := (w__13 : Bool)
        let w__16 ← (( do
          if ((← do
               (HaveEL EL3)) : Bool)
          then
            (do
              let w__15 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
              (pure ((((_get_SCR_EL3_Type_API w__15) == 0#1) : Bool))))
          else (pure false) ) : SailM Bool )
        let TrapEL3 := (w__16 : Bool)
        (pure ((Enable, TrapEL2, TrapEL3))))
    else
      (do
        if ((questionMark == EL1) : Bool)
        then
          (do
            let w__17 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
            let Enable := ((_get_SCTLR_EL1_Type_EnIA w__17) : (BitVec 1))
            let w__20 ← (( do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__19 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_API w__19) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL2 := (w__20 : Bool)
            let w__23 ← (( do
              if ((← do
                   (HaveEL EL3)) : Bool)
              then
                (do
                  let w__22 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                  (pure ((((_get_SCR_EL3_Type_API w__22) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL3 := (w__23 : Bool)
            (pure ((Enable, TrapEL2, TrapEL3))))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let w__24 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
                let Enable := ((_get_SCTLR_EL2_Type_EnIA w__24) : (BitVec 1))
                let TrapEL2 : Bool := false
                let w__27 ← (( do
                  if ((← do
                       (HaveEL EL3)) : Bool)
                  then
                    (do
                      let w__26 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                      (pure ((((_get_SCR_EL3_Type_API w__26) == 0#1) : Bool))))
                  else (pure false) ) : SailM Bool )
                let TrapEL3 := (w__27 : Bool)
                (pure ((Enable, TrapEL2, TrapEL3))))
            else
              (do
                if ((questionMark == EL3) : Bool)
                then
                  (do
                    let w__28 ← (( do readReg Register.SCTLR_EL3 ) : SailM (BitVec 64) )
                    let Enable := ((_get_SCTLR_EL3_Type_EnIA w__28) : (BitVec 1))
                    let TrapEL2 : Bool := false
                    let TrapEL3 : Bool := false
                    (pure ((Enable, TrapEL2, TrapEL3))))
                else (pure ((Enable, TrapEL2, TrapEL3)))))) ) : SailM ((BitVec 1) × Bool × Bool) )
  pure (APIAKey_EL1, Enable, TrapEL2, TrapEL3)

private def pacPrefixB : SailM (BitVec 128 × BitVec 1 × Bool × Bool) := do
  let TrapEL2 ← (( do (undefined_bool_at (← occLabel 1304) ()) ) : SailM Bool )
  let TrapEL3 ← (( do (undefined_bool_at (← occLabel 1305) ()) ) : SailM Bool )
  let Enable ← (( do (undefined_bitvector_at (← occLabel 1306) 1) ) : SailM (BitVec 1) )
  let w__0 ← (( do readReg Register.APIBKeyHi_EL1 ) : SailM (BitVec 64) )
  let w__1 ← (( do readReg Register.APIBKeyLo_EL1 ) : SailM (BitVec 64) )
  let APIBKey_EL1 : (BitVec 128) :=
    ((Sail.BitVec.extractLsb w__0 63 0) +++ (Sail.BitVec.extractLsb w__1 63 0))
  let w__2 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let questionMark := w__2.EL
  let (Enable, TrapEL2, TrapEL3) ← (( do
    if ((questionMark == EL0) : Bool)
    then
      (do
        let w__3 ← (( do (S1TranslationRegime__1 ()) ) : SailM (BitVec 2) )
        let IsEL1Regime : Bool := (w__3 == EL1)
        let w__6 ← (( do
          if (IsEL1Regime : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
              (pure ((_get_SCTLR_EL1_Type_EnIB w__4))))
          else
            (do
              let w__5 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
              (pure ((_get_SCTLR_EL2_Type_EnIB w__5)))) ) : SailM (BitVec 1) )
        let Enable := (w__6 : (BitVec 1))
        let w__13 ← (( do
          if ((← do
               if ((← do
                    (EL2Enabled ())) : Bool)
               then
                 (do
                   let w__8 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_API w__8) == 0#1) : Bool))))
               else (pure false)) : Bool)
          then
            (do
              if ((← do
                   let w__10 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_TGE w__10) == 0#1) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__11 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_E2H w__11) == 0#1) : Bool)))))
          else (pure false) ) : SailM Bool )
        let TrapEL2 := (w__13 : Bool)
        let w__16 ← (( do
          if ((← do
               (HaveEL EL3)) : Bool)
          then
            (do
              let w__15 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
              (pure ((((_get_SCR_EL3_Type_API w__15) == 0#1) : Bool))))
          else (pure false) ) : SailM Bool )
        let TrapEL3 := (w__16 : Bool)
        (pure ((Enable, TrapEL2, TrapEL3))))
    else
      (do
        if ((questionMark == EL1) : Bool)
        then
          (do
            let w__17 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
            let Enable := ((_get_SCTLR_EL1_Type_EnIB w__17) : (BitVec 1))
            let w__20 ← (( do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__19 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_API w__19) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL2 := (w__20 : Bool)
            let w__23 ← (( do
              if ((← do
                   (HaveEL EL3)) : Bool)
              then
                (do
                  let w__22 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                  (pure ((((_get_SCR_EL3_Type_API w__22) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL3 := (w__23 : Bool)
            (pure ((Enable, TrapEL2, TrapEL3))))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let w__24 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
                let Enable := ((_get_SCTLR_EL2_Type_EnIB w__24) : (BitVec 1))
                let TrapEL2 : Bool := false
                let w__27 ← (( do
                  if ((← do
                       (HaveEL EL3)) : Bool)
                  then
                    (do
                      let w__26 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                      (pure ((((_get_SCR_EL3_Type_API w__26) == 0#1) : Bool))))
                  else (pure false) ) : SailM Bool )
                let TrapEL3 := (w__27 : Bool)
                (pure ((Enable, TrapEL2, TrapEL3))))
            else
              (do
                if ((questionMark == EL3) : Bool)
                then
                  (do
                    let w__28 ← (( do readReg Register.SCTLR_EL3 ) : SailM (BitVec 64) )
                    let Enable := ((_get_SCTLR_EL3_Type_EnIB w__28) : (BitVec 1))
                    let TrapEL2 : Bool := false
                    let TrapEL3 : Bool := false
                    (pure ((Enable, TrapEL2, TrapEL3))))
                else (pure ((Enable, TrapEL2, TrapEL3)))))) ) : SailM ((BitVec 1) × Bool × Bool) )
  pure (APIBKey_EL1, Enable, TrapEL2, TrapEL3)

private def pacTailA (x y : BitVec 64) (fields : BitVec 128 × BitVec 1 × Bool × Bool) :
    SailM (BitVec 64) := do
  let (key, Enable, TrapEL2, TrapEL3) := fields
  if ((Enable == 0#1) : Bool)
  then (pure (x))
  else
    (do
      let w__30 ← (( do
        if ((TrapEL3 : Bool) : Bool)
        then
          (do
            (EL3SDDUndefPriority ()))
        else (pure false) ) : SailM Bool )
      if (w__30 : Bool)
      then sailThrow ((.Error_Undefined ()))
      else
        (do
          if (TrapEL2 : Bool)
          then
            (do
              (TrapPACUse EL2)
              (undefined_bitvector_at (← occLabel 1303) 64))
          else
            (do
              if (TrapEL3 : Bool)
              then
                (do
                  let w__33 ← (( do (EL3SDDUndef ()) ) : SailM Bool )
                  if (w__33 : Bool)
                  then sailThrow ((.Error_Undefined ()))
                  else
                    (do
                      (TrapPACUse EL3)
                      (undefined_bitvector_at (← occLabel 1302) 64)))
              else
                (do
                  (AddPAC x y key false)))))

private def pacTailB (x y : BitVec 64) (fields : BitVec 128 × BitVec 1 × Bool × Bool) :
    SailM (BitVec 64) := do
  let (key, Enable, TrapEL2, TrapEL3) := fields
  if ((Enable == 0#1) : Bool)
  then (pure (x))
  else
    (do
      let w__30 ← (( do
        if ((TrapEL3 : Bool) : Bool)
        then
          (do
            (EL3SDDUndefPriority ()))
        else (pure false) ) : SailM Bool )
      if (w__30 : Bool)
      then sailThrow ((.Error_Undefined ()))
      else
        (do
          if (TrapEL2 : Bool)
          then
            (do
              (TrapPACUse EL2)
              (undefined_bitvector_at (← occLabel 1308) 64))
          else
            (do
              if (TrapEL3 : Bool)
              then
                (do
                  let w__33 ← (( do (EL3SDDUndef ()) ) : SailM Bool )
                  if (w__33 : Bool)
                  then sailThrow ((.Error_Undefined ()))
                  else
                    (do
                      (TrapPACUse EL3)
                      (undefined_bitvector_at (← occLabel 1307) 64)))
              else
                (do
                  (AddPAC x y key false)))))

private theorem pacSplitA (x y : BitVec 64) :
    AddPACIA x y = (pacPrefixA >>= pacTailA x y) := by
  simp only [AddPACIA, pacPrefixA, pacTailA, bind_assoc, pure_bind]

private theorem pacSplitB (x y : BitVec 64) :
    AddPACIB x y = (pacPrefixB >>= pacTailB x y) := by
  simp only [AddPACIB, pacPrefixB, pacTailB, bind_assoc, pure_bind]

private theorem pacPrefixA_run (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true) :
    ∃ t, pacPrefixA s = .ok (
      Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get s.regs) 63 0 +++
        Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get s.regs) 63 0,
      _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get s.regs), false,
      haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) t ∧
      t.regs = s.regs := by
  let sites := [1299, 1300, 1301]
  let start := skipState sites s
  let a := skipState (LdstKit.regime0Sites s.regs) start
  let b := BtiStep.bumpsState (el2Sites s.regs) a
  have sameStart : start.regs = s.regs := skipState_regs _ _
  have sameA : a.regs = s.regs := (skipState_regs _ _).trans sameStart
  have sameB : b.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameA
  have s1 : S1TranslationRegime__1 () start = .ok EL2 a := by
    have el : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
    have query := LdstKit.s1Regime0_run' start (sameStart.symm ▸ cfg.noAArch32Above) (sameStart.symm ▸ cfg.aa64el0)
    rw [sameStart] at query
    simp only [S1TranslationRegime__1, Bind.bind, EStateM.bind, PreSail.readReg_apply, el,
      query, LdstKit.regime0, host, ↓reduceIte, a]
  have on2 : el2At s.regs = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp host).1).2
  have el2 : EL2Enabled () a = .ok true b := by
    have query := el2Query_run a (sameA.symm ▸ cfg.noAArch32Above) (sameA.symm ▸ cfg.aa64el0)
    simpa only [sameA, on2, b] using query
  have el3 : HaveEL EL3 b = .ok (haveEL s.regs EL3) b := by rw [Regime.haveEL_run, sameB]
  have p0 : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
  have ⟨tge, e2h⟩ := hostHcrBits s.regs host
  have init : bumpState 1301
      (bumpState 1300 (bumpState 1299 s)) = start := rfl
  cases api2 : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases has3 : haveEL s.regs EL3 <;>
    simp only [pacPrefixA, Bind.bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bool_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, PreSail.readReg_apply, pure, EStateM.pure, init,
      s1, el2, el3, sameStart, sameA, sameB, p0, tge, e2h, has3, api2, EL0, EL1, EL2,
      pstate_get, cfg.el0, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.true_and,
      beq_self_eq_true, BitVec.reduceBEq, ↓reduceIte]
  all_goals exact ⟨b, rfl, sameB⟩


private theorem pacPrefixB_run (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true) :
    ∃ t, pacPrefixB s = .ok (
      Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get s.regs) 63 0 +++
        Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get s.regs) 63 0,
      _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get s.regs), false,
      haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) t ∧
      t.regs = s.regs := by
  let sites := [1304, 1305, 1306]
  let start := skipState sites s
  let a := skipState (LdstKit.regime0Sites s.regs) start
  let b := BtiStep.bumpsState (el2Sites s.regs) a
  have sameStart : start.regs = s.regs := skipState_regs _ _
  have sameA : a.regs = s.regs := (skipState_regs _ _).trans sameStart
  have sameB : b.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameA
  have s1 : S1TranslationRegime__1 () start = .ok EL2 a := by
    have el : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
    have query := LdstKit.s1Regime0_run' start (sameStart.symm ▸ cfg.noAArch32Above) (sameStart.symm ▸ cfg.aa64el0)
    rw [sameStart] at query
    simp only [S1TranslationRegime__1, Bind.bind, EStateM.bind, PreSail.readReg_apply, el,
      query, LdstKit.regime0, host, ↓reduceIte, a]
  have on2 : el2At s.regs = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp host).1).2
  have el2 : EL2Enabled () a = .ok true b := by
    have query := el2Query_run a (sameA.symm ▸ cfg.noAArch32Above) (sameA.symm ▸ cfg.aa64el0)
    simpa only [sameA, on2, b] using query
  have el3 : HaveEL EL3 b = .ok (haveEL s.regs EL3) b := by rw [Regime.haveEL_run, sameB]
  have p0 : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
  have ⟨tge, e2h⟩ := hostHcrBits s.regs host
  have init : bumpState 1306
      (bumpState 1305 (bumpState 1304 s)) = start := rfl
  cases api2 : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases has3 : haveEL s.regs EL3 <;>
    simp only [pacPrefixB, Bind.bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bool_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, PreSail.readReg_apply, pure, EStateM.pure, init,
      s1, el2, el3, sameStart, sameA, sameB, p0, tge, e2h, has3, api2, EL0, EL1, EL2,
      pstate_get, cfg.el0, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.true_and,
      beq_self_eq_true, BitVec.reduceBEq, ↓reduceIte]
  all_goals exact ⟨b, rfl, sameB⟩




private theorem pacTailA_noME (x y : BitVec 64) (s : State) (key : BitVec 128)
    (enable : BitVec 1) (trap3 : Bool)
    (live : haltedAt s.regs = false)
    (sign : ∃ out t, AddPAC x y key false s = .ok out t)
    (trap : trap3 = true → ∃ t, TrapPACUse EL3 s = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (pacTailA x y (key, enable, false, trap3)) s ∧
      NoSee (pacTailA x y (key, enable, false, trap3) s) := by
  have disabled : enable = 0#1 ∨ enable = 1#1 := by
    have h := enable.isLt
    have l : enable.toNat = 0 ∨ enable.toNat = 1 := by omega
    exact l.imp (fun e => BitVec.eq_of_toNat_eq e) (fun e => BitVec.eq_of_toNat_eq e)
  rcases disabled with rfl | rfl
  · have ran : pacTailA x y (key, 0#1, false, trap3) s = .ok x s := rfl
    exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
  · cases trap3
    · obtain ⟨out, final, ordinary⟩ := sign
      have ran : pacTailA x y (key, 1#1, false, false) s = .ok out final := ordinary
      exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
    · obtain ⟨t, entered⟩ := trap rfl
      have ran : pacTailA x y (key, 1#1, false, true) s =
          .error (.User (.Error_ExceptionTaken ())) t := by
        simp only [pacTailA, Bind.bind, EStateM.bind, BitVec.reduceBEq, Bool.false_eq_true,
          ↓reduceIte, undefPriority_notHalted s live, undef_notHalted s live, entered]
      refine ⟨noME_iff.2 ?_, by rw [ran]; rfl⟩
      intro error finish actual
      rw [ran] at actual
      cases actual
      exact ⟨_, rfl⟩


private theorem pacTailB_noME (x y : BitVec 64) (s : State) (key : BitVec 128)
    (enable : BitVec 1) (trap3 : Bool)
    (live : haltedAt s.regs = false)
    (sign : ∃ out t, AddPAC x y key false s = .ok out t)
    (trap : trap3 = true → ∃ t, TrapPACUse EL3 s = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME (pacTailB x y (key, enable, false, trap3)) s ∧
      NoSee (pacTailB x y (key, enable, false, trap3) s) := by
  have disabled : enable = 0#1 ∨ enable = 1#1 := by
    have h := enable.isLt
    have l : enable.toNat = 0 ∨ enable.toNat = 1 := by omega
    exact l.imp (fun e => BitVec.eq_of_toNat_eq e) (fun e => BitVec.eq_of_toNat_eq e)
  rcases disabled with rfl | rfl
  · have ran : pacTailB x y (key, 0#1, false, trap3) s = .ok x s := rfl
    exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
  · cases trap3
    · obtain ⟨out, final, ordinary⟩ := sign
      have ran : pacTailB x y (key, 1#1, false, false) s = .ok out final := ordinary
      exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
    · obtain ⟨t, entered⟩ := trap rfl
      have ran : pacTailB x y (key, 1#1, false, true) s =
          .error (.User (.Error_ExceptionTaken ())) t := by
        simp only [pacTailB, Bind.bind, EStateM.bind, BitVec.reduceBEq, Bool.false_eq_true,
          ↓reduceIte, undefPriority_notHalted s live, undef_notHalted s live, entered]
      refine ⟨noME_iff.2 ?_, by rw [ran]; rfl⟩
      intro error finish actual
      rw [ran] at actual
      cases actual
      exact ⟨_, rfl⟩


/-- Host-mode PAC key selection uses the exact SCTLR and SCR controls read by
the Sail source. The caller provides the selected arithmetic and trap edges. -/
theorem pacEL0Key_noME (keyA : Bool) (x y : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true)
    (running : haltedAt s.regs = false)
    (ordinary : ∀ key t, t.regs = s.regs → ∃ out final, AddPAC x y key false t = .ok out final)
    (trap : ∀ t, t.regs = s.regs → haveEL t.regs EL3 = true →
      ∃ final, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) final) :
    NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s) := by
  have actualTrap (t : State) (same : t.regs = s.regs)
      (accepted : (haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) = true) :
      ∃ final, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) final :=
    trap t same (same.symm ▸ (Bool.and_eq_true_iff.mp accepted).1)
  cases keyA
  case false =>
    obtain ⟨t, fields, same⟩ := pacPrefixB_run s cfg host
    let k := Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get s.regs) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get s.regs) 63 0
    let enable := _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get s.regs)
    let trap3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)
    have step : pacEL0Key false x y s = pacTailB x y (k, enable, false, trap3) t := calc
      pacEL0Key false x y s = (pacPrefixB >>= pacTailB x y) s :=
        congrArg (fun m : SailM (BitVec 64) => m s) (pacSplitB x y)
      _ = _ := by
        change EStateM.bind pacPrefixB (pacTailB x y) s = _
        simp only [EStateM.bind, fields]
        rfl
    exact outcomes_of_eq step (pacTailB_noME x y t k enable trap3
      (same.symm ▸ running) (ordinary k t same) (actualTrap t same))
  case true =>
    obtain ⟨t, fields, same⟩ := pacPrefixA_run s cfg host
    let k := Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get s.regs) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get s.regs) 63 0
    let enable := _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get s.regs)
    let trap3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)
    have step : pacEL0Key true x y s = pacTailA x y (k, enable, false, trap3) t := calc
      pacEL0Key true x y s = (pacPrefixA >>= pacTailA x y) s :=
        congrArg (fun m : SailM (BitVec 64) => m s) (pacSplitA x y)
      _ = _ := by
        change EStateM.bind pacPrefixA (pacTailA x y) s = _
        simp only [EStateM.bind, fields]
        rfl
    exact outcomes_of_eq step (pacTailA_noME x y t k enable trap3
      (same.symm ▸ running) (ordinary k t same) (actualTrap t same))


end IsaWitness.Std.UserView.Decode
end
