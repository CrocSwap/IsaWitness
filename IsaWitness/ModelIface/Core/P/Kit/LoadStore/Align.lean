/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Align.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.P.Base.Regs.SP
public import IsaWitness.ModelIface.Core.P.Model.AlwaysErr

@[expose] public section

/-! # LOAD/STORE kit: the SP alignment check at EL0

`S1TranslationRegime EL0` as a value and a draw-site list (`regime0`, `regime0Sites`),
`SCTLR_read__1` at EL0
(`sctlr0`, one more draw at 667), and `CheckSPAlignment` as a program (`spCheckProg`), with run
lemmas. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem skipState_append (a b : List Nat) (s : State) : skipState (a ++ b) s = skipState b
    (skipState a s) := by
  simp [skipState, List.foldl_append]

theorem s1Regime0_eq (s : State) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0
    = true) :
    s1Regime0 s = (regime0 s.regs, skipState (regime0Sites s.regs) s) := by
  unfold s1Regime0
  rw [haveEL3_eq _ h32]
  cases h3 : hasEL3 s.regs
  · cases hv : featureAt s.regs .FEAT_VHE
    · simp [regime0, regime0Sites, hostAt, hostSites, hv, h3, skipState]
    · simp only [Bool.false_eq_true, ↓reduceIte, hv, hostSites_eq s h32 h64]
      simp [regime0, regime0Sites, h3, skipState, bumpsState]
  · have hu := elUsingSites EL3 s h32 el3_ne
    rw [h3] at hu
    simp only [↓reduceIte, hu, Bool.false_eq_true]
    have hr := bumpsState_regs [490, 487, 488] s
    have h32' : noAArch32Above (bumpsState [490, 487, 488] s).regs := by rw [hr]; exact h32
    have h64' : featureAt (bumpsState [490, 487, 488] s).regs .FEAT_AA64EL0 = true := by
        rw [hr]; exact h64
    rw [hr]
    cases hv : featureAt s.regs .FEAT_VHE
    · simp [regime0, regime0Sites, hostAt, hostSites, hv, h3, skipState, bumpsState]
    · simp only [↓reduceIte, hostSites_eq _ h32' h64', hr]
      simp [regime0, regime0Sites, h3, skipState, bumpsState, List.foldl_append]

theorem s1Regime0_run' (s : State) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
    .FEAT_AA64EL0 = true) :
    S1TranslationRegime EL0 s = .ok (regime0 s.regs) (skipState (regime0Sites s.regs) s) := by
  rw [s1Regime0_run, s1Regime0_eq s h32 h64]

theorem sctlrRead_run (s : State) (el : BitVec 2) (h : el = EL1 ∨ el = EL2) :
    SCTLR_read el s =
      .ok (if el = EL2 then Register.SCTLR_EL2.get s.regs else Register.SCTLR_EL1.get s.regs)
          (bumpState 667 s) := by
  rcases h with rfl | rfl <;>
  simp (config := { decide := true }) only [SCTLR_read, bind, EStateM.bind, ArmFull.occLabel,
      occLabel_run,
    ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, readReg,
        PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, EL1, EL2, EL3, Unreachable,
        bumpState,
    ite_true, ite_false, ArmFull.assert, PreSail.assert, Bool.false_eq_true, reduceCtorEq] <;> rfl

theorem sctlr1_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    SCTLR_read__1 () s = .ok (sctlr0 s.regs) (bumpState 667 (skipState (regime0Sites s.regs) s)) :=
        by
  unfold SCTLR_read__1 S1TranslationRegime__1
  have hin : (do let w ← readReg Register.PSTATE; S1TranslationRegime w.EL) s =
      .ok (regime0 s.regs) (skipState (regime0Sites s.regs) s) := by
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s) rfl).trans ?_
    rw [el0]; exact s1Regime0_run' s h32 h64
  refine (bind_okS hin).trans ?_
  rw [sctlrRead_run _ _ (by unfold regime0; split <;> simp)]
  simp only [sctlr0, regime0, skipState_regs]
  by_cases hh : hostAt s.regs <;> simp [hh, EL1, EL2]

theorem ae_spAlign : AlwaysErr (AArch64_SPAlignmentFault ()) := by
  delta AArch64_SPAlignmentFault
  ae_auto [ae_eoi, ae_take]

theorem checkSP_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    CheckSPAlignment () s =
      if spBad s.regs then AArch64_SPAlignmentFault () (spCheckState s) else
          .ok () (spCheckState s) := by
  unfold CheckSPAlignment
  refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 s el0)).trans ?_
  refine (bind_okS (s' := bumpState 1352 s)
    (a := oracleChoiceSource.chooseAt .bool (nextLabel 1352 s) s.choiceState) ?_).trans ?_
  · simp only [bind, EStateM.bind, occLabel_run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
    rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 1352 s)
      rfl).trans ?_
  have hel : (s.regs.PSTATE.EL == EL0) = true := by simp [el0, EL0]
  simp only [hel, ↓reduceIte]
  have hs := sctlr1_run (bumpState 1352 s) el0 h32 h64
  refine (bind_okS (s' := spCheckState s) (a := _get_SCTLRType_SA0 (sctlr0 s.regs) != 0#1) ?_).trans
      ?_
  · refine (bind_okS hs).trans ?_
    rfl
  unfold spBad
  by_cases hb : (_get_SCTLRType_SA0 (sctlr0 s.regs) != 0#1 && s.regs.SP_EL0 != Align_bits
      s.regs.SP_EL0 16) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]; rfl

theorem spCheckProg_run (k : Prog) (m : SailM Unit) (s : State) (el0 : s.regs.PSTATE.EL = 0#2)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hk : m (spCheckState s) = k.run (spCheckState s)) :
    (CheckSPAlignment () >>= fun _ => m) s = (spCheckProg k).run s := by
  have hst : skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s) =
      spCheckState s := by
    rw [skipState_append]; rfl
  simp only [spCheckProg, Prog.run_bump, Prog.run_skip, hst, Prog.run_test]
  have hr : (spCheckState s).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs]
  show EStateM.bind (CheckSPAlignment ()) (fun _ => m) s = _
  simp only [EStateM.bind]
  rw [checkSP_run s el0 h32 h64, hr]
  by_cases hb : spBad s.regs = true
  · simp only [hb, ↓reduceIte, Prog.run_call, Call.run, Exc.run]
    obtain ⟨e, s', he⟩ := ae_spAlign.err (spCheckState s)
    simp only [he]
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact hk

end
end IsaWitness.Std.LdstKit
