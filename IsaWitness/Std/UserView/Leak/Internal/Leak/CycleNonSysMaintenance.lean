-- SPDX-License-Identifier: Apache-2.0
module
public meta import Lean
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenance
import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Top
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6500000

/-- The A64 system class used for maintenance, including the separate encoding of SYSP. -/
def a64SystemClass (word : BitVec 32) : Bool :=
  (word &&& 0xffc00000#32 == 0xd5000000#32) ||
  (word.extractLsb' 19 13 == 0b1101010101001#13)

private theorem outsideSysTag (word : BitVec 32) (outside : a64SystemClass word = false) :
    ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb word 31 19)) ==
      0b1101010100001#13) = false := by
  change (word.extractLsb' 19 13 == 0b1101010100001#13) = false
  cases tag : (word.extractLsb' 19 13 == 0b1101010100001#13)
  · rfl
  have tagEq := beq_iff_eq.mp tag
  have mask : word &&& 0xffc00000#32 = 0xd5000000#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit below
    have exactBit := congrArg (fun v : BitVec 13 => v.getLsbD (bit - 19)) tagEq
    simp only [BitVec.getLsbD_extractLsb'] at exactBit
    simp only [BitVec.getLsbD_and]
    iterate 32
      rcases bit with _ | bit
      · simp (config := { decide := true }) at exactBit ⊢ <;>
          first | exact exactBit | exact exactBit.symm | rfl
    omega
  simp [a64SystemClass, mask] at outside

private theorem outsideSyslTag (word : BitVec 32) (outside : a64SystemClass word = false) :
    ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb word 31 19)) ==
      0b1101010100101#13) = false := by
  change (word.extractLsb' 19 13 == 0b1101010100101#13) = false
  cases tag : (word.extractLsb' 19 13 == 0b1101010100101#13)
  · rfl
  have tagEq := beq_iff_eq.mp tag
  have mask : word &&& 0xffc00000#32 = 0xd5000000#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit below
    have exactBit := congrArg (fun v : BitVec 13 => v.getLsbD (bit - 19)) tagEq
    simp only [BitVec.getLsbD_extractLsb'] at exactBit
    simp only [BitVec.getLsbD_and]
    iterate 32
      rcases bit with _ | bit
      · simp (config := { decide := true }) at exactBit ⊢ <;>
          first | exact exactBit | exact exactBit.symm | rfl
    omega
  simp [a64SystemClass, mask] at outside

private theorem outsideSyspTag (word : BitVec 32) (outside : a64SystemClass word = false) :
    ((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb word 31 19)) ==
      0b1101010101001#13) = false := by
  exact (Bool.or_eq_false_iff.mp outside).2

open Lean Elab Tactic Meta in
elab "maint_clean" : tactic => withMainContext do
  let g ← getMainGoal
  let old ← instantiateMVars (← g.getType)
  let t ← whnfR old
  let next ← if t != old then pure t else do
    let args := t.getAppArgs
    let some action := args.back? | throwError "not a program goal"
    let body := action.consumeMData
    if body == action then throwError "no program annotation"
    pure (mkAppN t.getAppFn (args.pop.push body))
  replaceMainGoal [← g.replaceTargetDefEq next]

private theorem sail_pure_bind {α β : Type} (x : α) (f : α → SailM β) :
    ((pure x : SailM α) >>= f) = f x := by
  funext s
  rfl

private theorem maint_unselected {α : Type} {c : Bool}
    (test : SailM Bool) (yes no : SailM α) (guard : c = false)
    (tail : MaintFreeRun no) :
    MaintFreeRun ((if c then test else pure false) >>=
      fun selected => if selected then yes else no) := by
  subst c
  simpa only [Bool.false_eq_true, ite_false, sail_pure_bind] using tail

open Lean Elab Tactic Meta in
elab "maint_guard " sys:ident sysl:ident sysp:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let (_, action, _) ← IsaWitness.Std.Kit.Closure.goalProgram t
  unless action.getAppFn.isConstOf ``Bind.bind do throwError "not a decoder bind"
  let test := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData
  unless test.getAppFn.isConstOf ``ite do throwError "not a guarded test"
  let condition := test.getAppArgs[1]!.consumeMData
  unless condition.getAppFn.isConstOf ``Eq do throwError "not a Boolean guard"
  let lhs := condition.getAppArgs[1]!.consumeMData
  for witness in #[sys, sysl, sysp] do
    let witnessExpr ← elabTerm (← `($witness:ident)) none
    let type ← whnfR (← inferType witnessExpr)
    let expected := type.getAppArgs[1]!.consumeMData
    if ← isDefEq lhs expected then
      let next := action.getAppArgs.back!.consumeMData
      let selected := (mkApp next (mkConst ``Bool.true)).headBeta.consumeMData
      let skipped := (mkApp next (mkConst ``Bool.false)).headBeta.consumeMData
      unless selected.getAppFn.isConstOf ``ite && skipped.getAppFn.isConstOf ``ite do
        throwError "expected the continuation to branch on the selected bit"
      let yes := selected.getAppArgs[3]!
      let no := skipped.getAppArgs[4]!
      let tail ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``MaintFreeRun #[no])
      let proof ← mkAppM ``maint_unselected #[test.getAppArgs[3]!, yes, no, witnessExpr, tail]
      (← getMainGoal).assign proof
      replaceMainGoal [tail.mvarId!]
      return
  throwError "guard belongs to another decoder dispatch"

local macro "prove_decode_maint" sys:ident sysl:ident sysp:ident : tactic =>
  `(tactic| repeat' first
    | maint_clean
    | maint_guard $sys:ident $sysl:ident $sysp:ident
    | assumption
    | (ev_head run Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | (ev_head ArmFull.writeReg; exact mt_writeReg _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact mt_writeReg _ _)
    | exact mt_writeReg _ _
    | events_prims closure
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem branchExcSys_maint (pc : Int) (word : BitVec 32) (outside : a64SystemClass word = false) :
    MaintFreeRun (__DecodeA64_BranchExcSys pc word : SailM Unit) := by
  have sys := outsideSysTag word outside
  have sysl := outsideSyslTag word outside
  have sysp := outsideSyspTag word outside
  unfold __DecodeA64_BranchExcSys
  prove_decode_maint sys sysl sysp

theorem decodeA64_noSys_maint {real : Type} [SailReal real] (pc : Int) (word : BitVec 32)
    (outside : a64SystemClass word = false) : MaintFreeRun (__DecodeA64 (real := real) pc word : SailM Unit) := by
  unfold __DecodeA64
  repeat' first
    | (ev_head __DecodeA64_BranchExcSys; exact branchExcSys_maint _ _ outside)
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto

theorem executeA64_noSys_maint {real : Type} [SailReal real] (word : BitVec 32)
    (outside : a64SystemClass word = false) : MaintFreeRun (__DecodeExecute (real := real) .__A64 word : SailM Unit) := by
  unfold __DecodeExecute __TryDecodeExecute ExecuteA64
  repeat' first
    | (ev_head __DecodeA64; exact decodeA64_noSys_maint _ _ outside)
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | ev_unfold_head
    | events_prims closure

/-- A reached A64 cycle outside the maintenance-capable system encodings appends no maintenance. -/
theorem topMaint_withoutSys {real : Type} [SailReal real] {s t : State}
    (off : Debug.Off s) (zero : EdesrZero s.regs) (btt : BttNotReset s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (word : BitVec 32) (observed : Exception.SvcDecode.cycleA64Word s = some word)
    (outside : a64SystemClass word = false)
    (ran : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    maintTrace (eventDelta s t) = [] := by
  apply MaintFreeAt.atResult ?_ ran
  apply topMaint_of_admittedWords off zero btt a64
  intro actual found
  rw [observed] at found
  have same := Option.some.inj found
  subst actual
  exact executeA64_noSys_maint word outside

end IsaWitness.Std.Leak
end
