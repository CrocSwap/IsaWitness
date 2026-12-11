/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Kit.Core.SuccessFrame
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.LeafAttributes
import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSystemPrefix
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleVectorResetSve
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleVectorResetSme
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Pair
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import IsaWitness.Std.UserView.Projection.Internal.ScopedCallGraph

/-! Paired PSTATE updates and streaming access checks for MSR immediate. -/

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxRecDepth 12000

private theorem smeAccessTrap_noOk (kind : SMEExceptionType) (el : BitVec 2) :
    ∀ s a t, SMEAccessTrap kind el s ≠ .ok a t := by
  unfold SMEAccessTrap
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun route => ?_
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => ?_
  cases route <;> exact IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _

private theorem checkedNoOk {α : Type} {m : SailM α} (none : ∀ s a t, m s ≠ .ok a t) :
    Checked m := by
  constructor
  · intro _ _ _ actual
    exact (none _ _ _ actual).elim
  · intro _ _ _ _ _ _ _ _ _ actual
    exact (none _ _ _ actual).elim

public theorem C6WalkQueryLeaf.ArmFull.Functions.SMEAccessTrap (kind : SMEExceptionType) (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.SMEAccessTrap kind el) :=
  checkedNoOk (smeAccessTrap_noOk kind el)

public section
#scoped_call_slice ArmFull.Functions.CheckSMEAccess
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 10 by walk_query_step

end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Core.SuccessFrame

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

public theorem smeAccessTrap_never (kind : SMEExceptionType) (el : BitVec 2) :
    NeverReturns (SMEAccessTrap kind el) :=
  smeAccessTrap_noOk kind el

private def eraseDraws (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  {s with choiceState := (default : IsaWitness.Std.State).choiceState, choiceOcc := default}

set_option isawitness.sourceFrame.noReturnFacts "smeAccessTrap_never" in
source_success_projection_frame smeAccess_onlyDraws : (CheckSMEAccess ()) using eraseDraws
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

theorem smeAccess_pair {D : Nat → Prop} {s t a b : IsaWitness.Std.State} (low : LowEq D s t)
    (left : CheckSMEAccess () s = .ok () a) (right : CheckSMEAccess () t = .ok () b) :
    a.events = s.events ∧ b.events = t.events ∧ LowEq D a b := by
  have al := smeAccess_onlyDraws s () a left
  have br := smeAccess_onlyDraws t () b right
  have eventA : a.events = s.events := congrArg (·.events) al
  have eventB : b.events = t.events := congrArg (·.events) br
  have occ : s.choiceOcc = t.choiceOcc := congrArg (·.choiceOcc) low.rest
  have oracle : s.choiceState = t.choiceState := congrArg (·.choiceState) low.rest
  have firstAppend : AppendsEvents s a [] := by simp [AppendsEvents, eventA]
  have secondAppend : AppendsEvents t b [] := by simp [AppendsEvents, eventB]
  have noReads : ReadsAgree s t [] := by simp [ReadsAgree]
  obtain ⟨_, _, after⟩ :=
    (C6WalkQueryLeaf.ArmFull.Functions.CheckSMEAccess ()).2
      ⟨low.regs, oracle, occ⟩ left right firstAppend secondAppend noReads
  refine ⟨eventA, eventB, ⟨after.pair.regs, ?_, ?_⟩⟩
  · have lmem : a.mem = s.mem := congrArg (·.mem) al
    have rmem : b.mem = t.mem := congrArg (·.mem) br
    simpa only [lmem, rmem] using low.mem
  · calc
      {a with regs := b.regs, mem := b.mem, events := b.events} =
          {s with regs := b.regs, mem := b.mem, events := b.events, choiceState := a.choiceState, choiceOcc := a.choiceOcc} :=
        congrArg (fun x : IsaWitness.Std.State => {x with regs := b.regs, mem := b.mem, events := b.events, choiceState := a.choiceState, choiceOcc := a.choiceOcc}) al
      _ = {t with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc} := by
        rw [after.pair.oracle, after.pair.occurrences]
        exact congrArg (fun x : IsaWitness.Std.State => {x with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc}) low.rest
      _ = b := by
        exact (congrArg (fun x : IsaWitness.Std.State => {x with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc}) br).symm
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 600000

private def zeroVectorView (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  {s with regs := userContentOf s.regs default}

private def NoEventPair (action : SailM Unit) : Prop :=
  ∀ {D : Nat → Prop} {s t a b : IsaWitness.Std.State},
    LowEq D s t → action s = .ok () a → action t = .ok () b →
    a.events = s.events ∧ b.events = t.events ∧ LowEq D a b

private theorem noEventPair_reset {m : SailM Unit}
    (frame : ∀ s t, m s = .ok () t → zeroVectorView t = zeroVectorView s) :
    NoEventPair m := by
  intro D s t a b low left right
  have aView := frame s a left
  have bView := frame t b right
  have aEv : a.events = s.events := congrArg (·.events) aView
  have bEv : b.events = t.events := congrArg (·.events) bView
  have aMem : a.mem = s.mem := congrArg (·.mem) aView
  have bMem : b.mem = t.mem := congrArg (·.mem) bView
  refine ⟨aEv, bEv, ⟨?_, ?_, ?_⟩⟩
  · apply userContentRegsEq_of_key (d := default)
    exact (congrArg (·.regs) aView).trans ((key_of_userContentRegsEq low.regs default).trans
      ((congrArg (·.regs) bView).symm))
  · simpa only [aMem, bMem] using low.mem
  · calc
      {a with regs := b.regs, mem := b.mem, events := b.events} =
          {s with regs := b.regs, mem := b.mem, events := b.events} :=
        congrArg (fun u : IsaWitness.Std.State => {u with regs := b.regs, mem := b.mem, events := b.events}) aView
      _ = {t with regs := b.regs, mem := b.mem, events := b.events} :=
        congrArg (fun u : IsaWitness.Std.State => {u with regs := b.regs, mem := b.mem, events := b.events}) low.rest
      _ = b := by
        have eq := congrArg (fun u : IsaWitness.Std.State => {u with regs := b.regs}) bView
        simpa only [zeroVectorView, ← bMem, ← bEv] using eq.symm

private theorem noEventPair_setMode (get : ProcState → BitVec 1) (set : BitVec 1 → ProcState → ProcState)
    (value : BitVec 1) (reset : SailM Unit) (resetPair : NoEventPair reset)
    (publicMode : ∀ a b : Regs, UserContentRegsEq a b → get a.PSTATE = get b.PSTATE)
    (publicWrite : ∀ a b : Regs, UserContentRegsEq a b →
      UserContentRegsEq {a with PSTATE := set value a.PSTATE} {b with PSTATE := set value b.PSTATE}) :
    NoEventPair (do
      let ps ← readReg Register.PSTATE
      if get ps != value then
        reset
        let ps ← readReg Register.PSTATE
        writeReg Register.PSTATE (set value ps)) := by
  intro D s t a b low left right
  have eq := publicMode _ _ low.regs
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE_get, ← eq] at left right
  split at left
  · rename_i active
    rw [ite_eq_left active] at right
    cases l : reset s with
    | error _ _ => simp only [EStateM.bind, l] at left; cases left
    | ok ignored sa =>
      cases r : reset t with
      | error _ _ => simp only [EStateM.bind, r] at right; cases right
      | ok ignored sb =>
        obtain ⟨evA, evB, after⟩ := resetPair low l r
        simp only [EStateM.bind, l] at left
        simp only [EStateM.bind, r] at right
        simp only [PreSail.readReg_apply, Register.PSTATE_get, PreSail.writeReg_apply, Register.PSTATE_set, EStateM.Result.ok.injEq] at left right
        obtain rfl := left.2
        obtain rfl := right.2
        exact ⟨evA, evB, ⟨publicWrite _ _ after.regs, after.mem,
          congrArg (fun u : IsaWitness.Std.State => {u with regs := {u.regs with PSTATE := set value u.regs.PSTATE}})
            after.rest⟩⟩
  · rename_i inactive
    rw [ite_eq_right inactive] at right
    obtain rfl := (EStateM.Result.ok.inj left).2
    obtain rfl := (EStateM.Result.ok.inj right).2
    exact ⟨rfl, rfl, low⟩

theorem setStreamingMode_pair (value : BitVec 1) : NoEventPair (SetPSTATE_SM value) :=
  noEventPair_setMode (·.SM) (fun v p => {p with SM := v}) value (ResetSVEState ())
    (noEventPair_reset fun s t ran => resetSVE_public () s () t ran)
    (fun _ _ h => (congrArg (fun r : Regs => r.PSTATE.SM) h).symm)
    (fun _ _ h => by
      unfold UserContentRegsEq at h ⊢
      exact (congrArg (fun r : Regs => {r with PSTATE := {r.PSTATE with SM := value}}) h).trans (by rfl))

theorem setZaMode_pair (value : BitVec 1) : NoEventPair (SetPSTATE_ZA value) :=
  noEventPair_setMode (·.ZA) (fun v p => {p with ZA := v}) value (ResetSMEState ())
    (noEventPair_reset fun s t ran => resetSME_public () s () t ran)
    (fun _ _ h => (congrArg (fun r : Regs => r.PSTATE.ZA) h).symm)
    (fun _ _ h => by
      unfold UserContentRegsEq at h ⊢
      exact (congrArg (fun r : Regs => {r with PSTATE := {r.PSTATE with ZA := value}}) h).trans (by rfl))
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 600000

private def directField : PSTATEField → Bool
  | .PSTATEField_SVCRSM | .PSTATEField_SVCRZA | .PSTATEField_SVCRSMZA | .PSTATEField_ALLINT => false
  | _ => true

private def operandBit (operand : BitVec 4) (index : Nat) : BitVec 1 :=
  BitVec.setWidth 1 (BitVec.join1 [BitVec.access operand index])

private def updatePstate (field : PSTATEField) (operand : BitVec 4) (p : ProcState) : ProcState :=
  let bit := operandBit operand
  match field with
  | .PSTATEField_SSBS => { p with SSBS := bit 0 }
  | .PSTATEField_SP => { p with SP := bit 0 }
  | .PSTATEField_DAIFSet =>
      { p with
        D := p.D ||| bit 3
        A := p.A ||| bit 2
        I := p.I ||| bit 1
        F := p.F ||| bit 0 }
  | .PSTATEField_DAIFClr =>
      { p with
        D := p.D &&& ~~~(bit 3)
        A := p.A &&& ~~~(bit 2)
        I := p.I &&& ~~~(bit 1)
        F := p.F &&& ~~~(bit 0) }
  | .PSTATEField_PAN => { p with PAN := bit 0 }
  | .PSTATEField_UAO => { p with UAO := bit 0 }
  | .PSTATEField_DIT => { p with DIT := bit 0 }
  | .PSTATEField_TCO => { p with TCO := bit 0 }
  | .PSTATEField_PM => { p with PM := bit 0 }
  | _ => p

private def updateRegs (field : PSTATEField) (operand : BitVec 4) (r : Regs) : Regs :=
  { r with PSTATE := updatePstate field operand r.PSTATE }

private theorem updateRegs_agree (field : PSTATEField) (operand : BitVec 4) {a b : Regs}
    (same : UserContentRegsEq a b) : UserContentRegsEq (updateRegs field operand a) (updateRegs field operand b) := by
  unfold UserContentRegsEq at same ⊢
  refine (congrArg (updateRegs field operand) same).trans ?_
  cases field <;> rfl

private theorem exactImmediateState (field : PSTATEField) (operand : BitVec 4) (direct : directField field = true)
    (s : IsaWitness.Std.State) :
    execute_aarch64_instrs_system_register_cpsr field operand s = .ok () {s with regs := updateRegs field operand s.regs} := by
  cases field
  all_goals simp only [directField, Bool.false_eq_true] at direct
  all_goals simp only [execute_aarch64_instrs_system_register_cpsr, Bind.bind, EStateM.bind,
    PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set, updateRegs, updatePstate, operandBit]
  all_goals rfl

theorem directImmediate_pair {D : Nat → Prop} {s t a b : IsaWitness.Std.State}
    (field : PSTATEField) (operand : BitVec 4) (direct : directField field = true)
    (low : LowEq D s t)
    (left : execute_aarch64_instrs_system_register_cpsr field operand s = .ok () a)
    (right : execute_aarch64_instrs_system_register_cpsr field operand t = .ok () b) :
    a.events = s.events ∧ b.events = t.events ∧ LowEq D a b := by
  rw [exactImmediateState field operand direct] at left right
  obtain rfl := (EStateM.Result.ok.inj left).2
  obtain rfl := (EStateM.Result.ok.inj right).2
  refine ⟨rfl, rfl, ⟨updateRegs_agree field operand low.regs, low.mem, ?_⟩⟩
  exact congrArg (fun x : IsaWitness.Std.State => {x with regs := updateRegs field operand x.regs}) low.rest
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

private theorem noEventPair_then {first next : SailM Unit}
    (head : NoEventPair first) (tail : NoEventPair next) :
    NoEventPair (first >>= fun _ => next) := by
  intro D s t a b low left right
  obtain ⟨lu, s', leftFirst, leftNext⟩ := bind_success first (fun _ => next) left
  obtain ⟨ru, t', rightFirst, rightNext⟩ := bind_success first (fun _ => next) right
  cases lu
  cases ru
  obtain ⟨e1, e2, middle⟩ := head low leftFirst rightFirst
  obtain ⟨e3, e4, final⟩ := tail middle leftNext rightNext
  exact ⟨e3.trans e1, e4.trans e2, final⟩

private def selectedField : PSTATEField → Bool
  | .PSTATEField_SSBS | .PSTATEField_DIT | .PSTATEField_TCO | .PSTATEField_DAIFSet | .PSTATEField_DAIFClr
  | .PSTATEField_SVCRSM | .PSTATEField_SVCRZA | .PSTATEField_SVCRSMZA => true
  | _ => false

theorem selectedImmediate_pair (field : PSTATEField) (operand : BitVec 4) (selected : selectedField field = true) :
    NoEventPair (execute_aarch64_instrs_system_register_cpsr field operand) := by
  cases field
  all_goals simp only [selectedField, Bool.false_eq_true] at selected
  all_goals first
    | exact directImmediate_pair _ _ rfl
    | skip
  · exact noEventPair_then smeAccess_pair (setStreamingMode_pair _)
  · exact noEventPair_then smeAccess_pair (setZaMode_pair _)
  · exact noEventPair_then smeAccess_pair (noEventPair_then (setStreamingMode_pair _) (setZaMode_pair _))

private theorem actionLeak_of_noEventPair {action : SailM Unit} (paired : NoEventPair action) :
    ActionLeakPreserved action := by
  apply ActionLeakPreserved.intro
  intro D s t a b low left right _ _ _ _
  obtain ⟨first, second, related⟩ := paired low left right
  have empty (u v : IsaWitness.Std.State) (events : v.events = u.events) : eventDelta u v = [] := by
    simp [eventDelta, events]
  rw [empty _ _ first, empty _ _ second]
  exact ⟨rfl, ⟨related.regs, fun pa outside => related.mem pa (fun hit => outside (.inl hit)), related.rest⟩⟩
end
