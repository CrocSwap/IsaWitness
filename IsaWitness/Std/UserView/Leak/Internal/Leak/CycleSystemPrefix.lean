/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBranchPair

/-! Paired execution through decode and the system access check. -/

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.Forms.System

set_option autoImplicit false

theorem prefix_actionLeakPreserved (see : Int) (sites : List Nat) (p : Prog)
    (body : ActionLeakPreserved p.run) :
    ActionLeakPreserved (BtiStep.decodePrefix see sites p).run := by
  apply ActionLeakPreserved.intro
  intro D s t a b low left right publicReads va maint pc
  let pref (before : IsaWitness.Std.State) :=
    BtiStep.bumpsState sites {before with regs := Register.SEE.set see before.regs}
  have doneLeft : p.run (pref s) = .ok () a := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using left
  have doneRight : p.run (pref t) = .ok () b := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using right
  have delta (before after : IsaWitness.Std.State) :
      eventDelta (pref before) after = eventDelta before after := by
    unfold eventDelta
    rw [prefix_events see sites before]
  rw [← delta s a] at publicReads va maint ⊢
  rw [← delta t b] at va maint ⊢
  exact ActionLeakPreserved.elim body (lowEq_decodePrefix see sites low) doneLeft doneRight publicReads va maint pc

theorem eod_actionLeakPreserved (bti : Bool) (p : Prog) (body : ActionLeakPreserved p.run) :
    ActionLeakPreserved (EodCases.eodW bti p).run := by
  cases bti
  · exact body
  · apply ActionLeakPreserved.intro
    intro D s t a b low left right publicReads va maint pc
    exact ActionLeakPreserved.elim body low (btiTail_of_success p s a left)
      (btiTail_of_success p t b right) publicReads va maint pc

theorem accessCheck_actionLeakPreserved
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) (tail : SailM Unit) (rest : ActionLeakPreserved tail) :
    ActionLeakPreserved (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) := by
  have continuation {s t : IsaWitness.Std.State}
      (actual : (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) s = .ok () t) :
      tail s = .ok () t := by
    simp only [Bind.bind, EStateM.bind] at actual
    cases guard : AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir s with
    | error err u => rw [guard] at actual; cases actual
    | ok value u =>
      cases value
      have unchanged := MsrImmediate.checkSystemAccess_frame op0 op1 crn crm op2 rt dir s () u guard
      change u = s at unchanged
      simpa only [guard, unchanged] using actual
  apply ActionLeakPreserved.intro
  intro D s t a b low left right reads va maint pc
  exact ActionLeakPreserved.elim rest low (continuation left) (continuation right) reads va maint pc
end
