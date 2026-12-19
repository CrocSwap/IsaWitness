/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.AccessDefs
public import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

private theorem append_sites (xs ys : List Nat) (s : State) :
    BtiStep.bumpsState (xs ++ ys) s =
      BtiStep.bumpsState ys (BtiStep.bumpsState xs s) :=
  List.foldl_append

private theorem bump_regs_eq (k : Nat) (s : State) :
    (bumpState k s).regs = s.regs := rfl

private theorem stream_run (p : Prog) (s : State) (h : Access s.regs) :
    (checkStreaming p).run s =
      p.run (BtiStep.bumpsState (if streaming s.regs then
        hostSites s.regs ++ el2Sites s.regs else []) s) := by
  cases hs : streaming s.regs with
  | false => simp [checkStreaming, testRegs, hs, BtiStep.bumpsState]
  | true =>
    obtain ⟨hf, h1, h23⟩ := h.fa64 hs
    simp only [checkStreaming, testRegs, Prog.run_test, hs, ↓reduceIte, askFullA64_run,
      fullA64Plan, hf, h1, h23]

private theorem cptr_run (p : Prog) (s : State) (h : FPAccess s.regs) :
    (checkCptr p).run s =
      p.run (BtiStep.bumpsState (el2Sites s.regs ++
        (if el2At s.regs && el2TrapUsesFpen s.regs then [2416] else [])) s) := by
  rw [checkCptr, askEL2_run, append_sites]
  cases he : el2At s.regs with
  | false =>
    simp only [afterEL2Query, checkEL3, testRegs, Prog.run_test, BtiStep.bumpsState_regs,
      h.el3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    cases hu : el2TrapUsesFpen s.regs with
    | false =>
      simp only [afterEL2Query, checkEL3, testRegs, Prog.run_test, BtiStep.bumpsState_regs,
        hu, h.tfp he hu, h.el3, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rfl
    | true =>
      simp only [afterEL2Query, checkEL3, testRegs, Prog.run_test, Prog.run_bump,
        bump_regs_eq, BtiStep.bumpsState_regs, hu, h.el2 he hu, h.el3,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem fpen_run (p : Prog) (s : State) (h : FPAccess s.regs) :
    (checkFpen p).run s =
      p.run (BtiStep.bumpsState (hostSites s.regs ++ (if hostAt s.regs then [] else [2417])
        ++ el2Sites s.regs ++
        (if el2At s.regs && el2TrapUsesFpen s.regs then [2416] else [])) s) := by
  rw [checkFpen, askHost_run, append_sites, append_sites, append_sites]
  cases hh : hostAt s.regs with
  | true =>
    simp only [↓reduceIte, cptr_run _ _ (show FPAccess
      (BtiStep.bumpsState (hostSites s.regs) s).regs from by
        rw [BtiStep.bumpsState_regs]; exact h), BtiStep.bumpsState_regs, append_sites]
    rfl
  | false =>
    have h' : FPAccess (bumpState 2417 (BtiStep.bumpsState (hostSites s.regs) s)).regs := by
      rw [bump_regs_eq, BtiStep.bumpsState_regs]
      exact h
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bump, testRegs, Prog.run_test,
      bump_regs_eq, BtiStep.bumpsState_regs, h.el1 hh, cptr_run _ _ h', append_sites]
    rfl

theorem access_run (p : Prog) (s : State) (h : Access s.regs) :
    (checkAdvSimd p).run s = p.run (accessEnd s) := by
  rw [checkAdvSimd, fpen_run _ _ h.toFPAccess, stream_run _ _ (by
    rw [BtiStep.bumpsState_regs]; exact h), BtiStep.bumpsState_regs, accessEnd, accessSites]
  simp only [append_sites]

theorem write_run {n : Nat} (d : Fin 32) (v : Regs → BitVec n) (s : State) :
    (SimdReg.writeV d v).run s = .ok () (writeEnd d (v s.regs) s) := by
  cases hs : streaming s.regs <;>
    simp only [SimdReg.writeV, testRegs, Prog.run_test, hs, Bool.false_eq_true,
      ↓reduceIte, lengthSetup_run, askEnabled_run, BtiStep.bumpsState_regs,
      writeEnd, writeSites, append_sites] <;>
    rw [SimdReg.storeWith_run, BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]
  all_goals
    generalize ht : BtiStep.bumpsState (activePlan s.regs).2 _ = t
    have hr := congrArg (fun u : State => u.regs) ht
    simp only [BtiStep.bumpsState_regs] at hr
    rw [hr]
    rfl

end IsaWitness.Release.TwoRun.Simd
