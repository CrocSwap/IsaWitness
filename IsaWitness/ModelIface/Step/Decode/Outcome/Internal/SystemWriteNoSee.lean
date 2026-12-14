/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemWriteNoSee01
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0TryCatch
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeEarly
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegWrite
end

namespace IsaWitness.Std.UserView.Decode
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Kit.Tools.NoUser

#system_nonsee ArmFull.Functions.X_set

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- v10 (patch 012): the restoring wrapper raises only the user exceptions of the wrapped handler
    (the handler
rethrows it; `X_set` raises no user exception, `xset_frame`). -/
theorem nub_restoringXt {P : ArmFull.exception → Prop} {el op0 : BitVec 2} {op1 : BitVec 3}
    {crn : BitVec 4}
    {op2 : BitVec 3} {crm : BitVec 4} {t : Int} (b : Bool) (v : BitVec 64)
    (h : NoUserBut P (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t))
    (hx : NoUserBut P (X_set t 64 v)) :
    NoUserBut P (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t b v) := by
  intro before e after hr
  unfold AArch64_AutoGen_SysRegWriteRestoringXt at hr
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, EStateM.Backtrackable.restore,
    EStateM.dummyRestore] at hr
  cases hm : AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t before with
  | ok a s0 => rw [hm] at hr; cases hr
  | error e0 s0 =>
    rw [hm] at hr
    cases e0 with
    | User u =>
      cases b with
      | false =>
        simp only [ite_false, Bool.false_eq_true, bind, EStateM.bind, pure, EStateM.pure,
          ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] at hr
        cases hr; exact h _ _ _ hm
      | true =>
        simp only [ite_true, bind, EStateM.bind] at hr
        cases hxs : X_set t 64 v s0 with
        | ok _ s1 =>
          rw [hxs] at hr
          simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] at hr
          cases hr; exact h _ _ _ hm
        | error e2 s1 =>
          rw [hxs] at hr
          cases e2 with
          | User eu => cases hr; exact hx _ _ _ hxs
          | _ => cases hr
    | _ => simp only [EStateM.throw] at hr; cases hr

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Seeds the `#system_nonsee` cache (names under `SystemNoSee._nu`), so the generator does not
    unfold the try. -/
theorem SystemNoSee._nu.ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt (el op0 : BitVec 2)
    (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (b : Bool) (v : BitVec 64) :
    NoUserBut nonSee
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t b
         v) :=
  nub_restoringXt b v
      (SystemNoSee.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t)
      (SystemNoSee.ArmFull.Functions.X_set t 64 v)

end
end IsaWitness.Std.UserView.Decode

public section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
#system_nonsee_early ArmFull.Functions.AArch64_SysRegWrite
#system_nonsee ArmFull.Functions.AArch64_SysRegWrite
end

namespace IsaWitness.Std.UserView.Decode
public section
/-- Every raw system-register write excludes decoder retry for every selector and initial state. -/
theorem sysRegWrite_noSee (op0 op1 crn crm op2 rt : Int) (s : State) :
    NoSee (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 rt s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 rt) s

end
end IsaWitness.Std.UserView.Decode
