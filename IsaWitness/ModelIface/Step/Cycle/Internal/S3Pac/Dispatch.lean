/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Prefix

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem pac_step_pf
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)
    (hS6 : IsaWitness.Std.Cycle.s6_exceptionEntry_stmt)
    (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hB : DataMemoryBacked sX)
    (hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true)
    (hWd : W.Pairwise Exception.Disj)
    (hI : ExecInvW W sX u)
    (hRC : Loc.field .RC ∈ W)
    (hDone12 : PacEl12Done W sX E)
    (hEl3Cb : PacEl3Callback W sX Iw E)
    (op : PacOp) :
    StepOK (ExecInvW W sX) Iw E ((Call.pac op).run u) := by
  cases op with
  | strip p d => exact pacStrip_runOK2 (hB.cfg _) hI d
  | add k p m =>
    exact stepOK_of_keyedPrefix hS6 hEd hI hDone12 hEl3Cb (keyedPrefix_add hI k p m)
      (fun t ht _ => stepOK_of_rcFramed hCfgLocal hWd hRC ht
        (addPAC_rcFramed p m _ _ hB ht.1.1 (pacMtxOK_of_execInvW ht hM)))
  | auth k p m c =>
    refine stepOK_of_keyedPrefix hS6 hEd hI hDone12 hEl3Cb (keyedPrefix_auth hI k p m c)
      (fun t ht _ => ?_)
    rcases auth_rcFramed (E := E) p m (pacKeyBits k u.regs) (pacKeyIsData k) (pacKeyNum k) c
        hB ht.1.1 (pacMtxOK_of_execInvW ht hM)
        (fun t1 hr hm htg code =>
          pacFail_taken hS6 hEd (execInvW_of_rcOnly hCfgLocal hWd hRC ht hr hm htg) hDone12 code)
      with ⟨v, t', hrun, hr, hm, htg⟩ | ⟨out, hrun, hDone⟩
    · rw [hrun]; exact execInvW_of_rcOnly hCfgLocal hWd hRC ht hr hm htg
    · rw [hrun]; exact ⟨by simp [IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  | addGeneric p m =>
    exact stepOK_of_keyedPrefix hS6 hEd hI hDone12 hEl3Cb (keyedPrefix_ga hI p m)
      (fun t ht _ => stepOK_of_rcFramed hCfgLocal hWd hRC ht (gaBody_rcFramed p m _ t))

end IsaWitness.ModelIface.Step.S3Pac
