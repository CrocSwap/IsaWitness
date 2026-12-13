/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: execute the optional tail writes from their exact source control observations.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem

namespace IsaWitness.Std.Exception
set_option autoImplicit false

omit hMF in
/-- Final optional PSTATE fields set prior to branching to the exception vector. -/
def pstateTailUpdate (p : ProcState) (uao bti ssbs mte : Bool) (sctlr : BitVec 64) : ProcState :=
  let p := if uao then { p with UAO := 0#1 } else p
  let p := if bti then { p with BTYPE := 0#2 } else p
  let p := if ssbs then { p with SSBS := _get_SCTLRType_DSSBS sctlr } else p
  if mte then { p with TCO := 1#1 } else p

omit hMF in
def post5TailPstate (p : ProcState) (r : Regs) (sctlr : BitVec 64) : ProcState :=
  pstateTailUpdate p (featureAt r .FEAT_UAO) (featureAt r .FEAT_BTI) (featureAt r .FEAT_SSBS)
    (featureAt r .FEAT_MTE) sctlr

private theorem preserveSctlr_after_pstate (r : Regs) (p : ProcState) (el : BitVec 2) :
    entrySctlr el (Register.PSTATE.set p r) = entrySctlr el r := by
  by_cases one : el = EL1 <;> by_cases two : el = EL2 <;>
    simp only [entrySctlr, one, two, ite_true, ite_false] <;> rfl

private theorem preserveSctlr_after_btypeNext (r : Regs) (v : BitVec 2) (el : BitVec 2) :
    entrySctlr el (Register.BTypeNext.set v r) = entrySctlr el r := by
  by_cases one : el = EL1 <;> by_cases two : el = EL2 <;>
    simp only [entrySctlr, one, two, ite_true, ite_false] <;> rfl

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
theorem pstateTail_value (s t : State) (above : s.regs.PSTATE.EL ≠ EL0)
    (ok : pstateTail s = .ok () t) :
    t.regs.PSTATE = post5TailPstate s.regs.PSTATE s.regs (entrySctlr s.regs.PSTATE.EL s.regs) := by
  unfold pstateTail at ok
  have haveUao (z : State) : HaveUAOExt () z = .ok (featureAt z.regs .FEAT_UAO) z :=
    isFeatureImplemented_query _ _
  have haveBti (z : State) : HaveBTIExt () z = .ok (featureAt z.regs .FEAT_BTI) z :=
    haveBTIExt_query _
  have haveSsbs (z : State) : HaveSSBSExt () z = .ok (featureAt z.regs .FEAT_SSBS) z :=
    isFeatureImplemented_query _ _
  have haveMte (z : State) : HaveMTEExt () z = .ok (featureAt z.regs .FEAT_MTE) z :=
    isFeatureImplemented_query _ _
  have regRead (z : State) : ArmFull.readReg Register.PSTATE z = .ok z.regs.PSTATE z := rfl
  have writeP (p : ProcState) (z : State) :
      ArmFull.writeReg Register.PSTATE p z =
        .ok .unit { z with regs := Register.PSTATE.set p z.regs } := rfl
  have writeB (v : BitVec 2) (z : State) :
      ArmFull.writeReg Register.BTypeNext v z =
        .ok .unit { z with regs := Register.BTypeNext.set v z.regs } := rfl
  have featureAfterP (r : Regs) (p : ProcState) (f : Feature) :
      featureAt (Register.PSTATE.set p r) f = featureAt r f := rfl
  have featureAfterB (r : Regs) (v : BitVec 2) (f : Feature) :
      featureAt (Register.BTypeNext.set v r) f = featureAt r f := rfl
  have featureAfterDraw (z : State) (n : Nat) (f : Feature) :
      featureAt (bumpState n z).regs f = featureAt z.regs f := rfl
  have sctlrRead (z : State) (h : z.regs.PSTATE.EL = s.regs.PSTATE.EL)
      (ctrl : entrySctlr s.regs.PSTATE.EL z.regs = entrySctlr s.regs.PSTATE.EL s.regs) :
      SCTLR_read__1 () z = .ok (entrySctlr s.regs.PSTATE.EL s.regs) (bumpState 667 z) := by
    rw [sctlr_current_entry_eq _ _ h above, sctlr_entry_run _ _ above, ctrl]

  let afterU : State :=
      { s with regs := Register.PSTATE.set { s.regs.PSTATE with UAO := 0#1 } s.regs }
  let afterB (z : State) : State :=
    let r := Register.PSTATE.set { z.regs.PSTATE with BTYPE := 0#2 } z.regs
    { z with regs := Register.BTypeNext.set 0#2 r }
  have ctlS := sctlrRead s rfl rfl
  have ctlU := sctlrRead afterU rfl (by dsimp only [afterU]; rw [preserveSctlr_after_pstate])
  have ctlB := sctlrRead (afterB s) rfl (by
      dsimp only [afterB]; rw [preserveSctlr_after_btypeNext, preserveSctlr_after_pstate])
  have ctlUB := sctlrRead (afterB afterU) rfl (by
    dsimp only [afterB, afterU]
    rw [preserveSctlr_after_btypeNext, preserveSctlr_after_pstate, preserveSctlr_after_pstate])
  dsimp only [afterB, afterU] at ctlU ctlB ctlUB

  -- The four guards read FeatureImpl. The two prior PSTATE writes and BTypeNext
  -- cannot change the selected SCTLR or the current exception level.
  cases uao : featureAt s.regs .FEAT_UAO <;>
    cases bti : featureAt s.regs .FEAT_BTI <;>
    cases ssbs : featureAt s.regs .FEAT_SSBS <;>
    cases mte : featureAt s.regs .FEAT_MTE
  all_goals
    simp only [post5TailPstate, pstateTailUpdate, uao, bti, ssbs, mte, Bool.false_eq_true, ite_true,
        ite_false]
    simp only [Bind.bind, EStateM.bind, haveUao, haveBti, haveSsbs, haveMte, regRead, writeP,
        writeB,
      featureAfterP, featureAfterB, featureAfterDraw, uao, bti, ssbs, mte, Bool.false_eq_true,
      ite_true, ite_false, Pure.pure, EStateM.pure] at ok
  all_goals
    try simp only [ctlS, ctlU, ctlB, ctlUB, EStateM.bind, haveMte, regRead, writeP, featureAfterP,
          featureAfterB, featureAfterDraw,
      mte, Bool.false_eq_true, ite_true, ite_false, Pure.pure, EStateM.pure] at ok
    cases ok
    rfl

set_option maxRecDepth 8192 in
source_success_projection_frame vecTail_pstate : (fun (vo : Int) => vecTail vo) using pst

end IsaWitness.Std.Exception
