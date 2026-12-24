/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.MachinePrimitives
public import IsaWitness.Release.Export.BtypeNextCycle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
import IsaWitness.ModelIface.Decode.Export.EretRun
import IsaWitness.ModelIface.Arch.Export.FetchByBytes
import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# One return from the kernel

An ERET at EL2 that lands at EL0, put together from its parts, for every start state `u`: the fetch
of the instruction, the run of the ERET handler with the end of the cycle (`Returns`), and a few
settings. `assembled` gives the registers of the end state, and its memory: the memory after the
fetch (`f`), not that of the start state `u`. Tags and events are not stated. No address, no program
and no memory layout occurs here.

`FetchByBytes` is imported although no proof here uses it: it is the way to get the hypothesis
`fetch` for a concrete state, and the import shows that both can be used in one file.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KernelReturn
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.ModelIface.Decode.Export.EretRun
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

/-- EDSCR as read, with PipeAdv set. -/
def piped (r : Regs) : BitVec 32 :=
  _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1

/-- State in which the fetch starts. -/
def atFetch (u : State) : State :=
  let r1 := Register.MDCCSR_EL0.set (Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get u.regs)
    30 29 (BitVec.slice (piped u.regs) 29 2)) u.regs
  let r2 := Register._EDSCR.set (piped u.regs) r1
  { u with regs := Register.ShouldAdvanceSS.set true (Register.ShouldAdvanceIT.set false r2) }

/-- Registers when the decoder starts, `r` being those after the fetch. -/
def beforeDecode (r : Regs) : Regs :=
  Register.__currentCond.set 0xE#4 (Register.__ThisInstr.set eretWord
    (Register.__ThisInstrEnc.set .__A64 (Register.__ExclusiveMonitorSet.set false
      (Register.__BranchTaken.set false r))))

/-- No statistical profiling sample in flight and no event counter running. -/
def countersOff (r : Regs) : Bool :=
  Register.SPESampleInFlight.get r == false &&
    (_get_PMCR_EL0_Type_E (Register.PMCR_EL0.get r) == 0#1 &&
    _get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get r) == 0#1)

private theorem read_ok {α : Type} (r : RegisterRef Regs α) (s : State) :
    readReg r s = .ok (r.get s.regs) s := by
  first | rfl | simp only [PreSail.readReg_apply]

/-- With the counters off, a PMU event changes nothing. -/
theorem event_run (e : BitVec 16) (s : State) (h : countersOff s.regs = true) :
    (PMUEvent e : SailM Unit) s = .ok () s := by
  simp only [countersOff, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [PMUEvent, PMUEvent__1, bind, EStateM.bind, read_ok, h1, h2, h3, pure,
    EStateM.pure, Bool.false_eq_true, ↓reduceIte, BEq.rfl]

/-- `s` in everything but the choice counters. -/
structure Like (s t : State) : Prop where
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  events : t.events = s.events

theorem Like.trans {a b c : State} (h : Like a b) (g : Like b c) : Like a c :=
  ⟨g.regs.trans h.regs, g.mem.trans h.mem, g.tags.trans h.tags, g.events.trans h.events⟩

/-- Profiling answers no in every state with these registers. -/
def ProfilingOff (r : Regs) : Prop := ∀ s : State, s.regs = r →
  ∃ t, StatisticalProfilingEnabled () s = .ok false t ∧ Like s t

theorem mid_run {f : State}
    (emu : Register.__emulator_termination_opcode.get f.regs = none)
    (pmu : countersOff f.regs = true) (spe : ProfilingOff (beforeDecode f.regs)) :
    ∃ m, userMid .__A64 eretWord f = .ok () m ∧ Like { f with regs := beforeDecode f.regs } m := by
  let g0 : State := { f with regs := Register.__BranchTaken.set false f.regs }
  let g1 : State := { f with regs := Register.__ExclusiveMonitorSet.set false g0.regs }
  obtain ⟨c, hc⟩ : ∃ c, __DefaultCond .__A64 g1 = .ok 0xE#4 { g1 with choiceOcc := c } := ⟨_, rfl⟩
  let g2 : State := { g1 with choiceOcc := c, regs := beforeDecode f.regs }
  obtain ⟨m, hm, like⟩ := spe g2 rfl
  refine ⟨m, ?_, ⟨like.regs, like.mem, like.tags, like.events⟩⟩
  unfold userMid
  refine bind_ok (a := ()) (t := f) ?_ (bind_ok (event_run _ f pmu)
    (bind_ok (a := ()) (t := g0) rfl (bind_ok (a := ()) (t := g1) rfl
      (bind_ok hc (bind_ok (a := ()) (t := g2) rfl ?_)))))
  · unfold __CheckForEmulatorTermination
    refine bind_ok (a := none) (t := f) ?_ rfl
    exact congrArg (fun o => EStateM.Result.ok o f) emu
  · unfold SPEPreExecution
    exact bind_ok hm rfl

/-- Registers when the ERET handler starts. -/
def beforeEret (r : Regs) : Regs := Register.SEE.set 203 (beforeDecode r)

/-- What the handler and the end of the cycle have to give, for every choice counter: the end
state has the registers `R` and the memory of `f`. -/
def Returns (f : State) (R : Regs) : Prop := ∀ m, Like { f with regs := beforeEret f.regs } m →
  ∃ y t, execute_aarch64_instrs_branch_unconditional_eret false true m = .ok () y ∧
    countersOff y.regs = true ∧ userEnd y = .ok () t ∧ t.regs = R ∧ t.mem = f.mem

theorem branch_bind {α β : Type} (c : Prop) [Decidable c] (x y : SailM α) (f : α → SailM β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem split_run (real : Type) [SailReal real] :
    (__InstructionExecute (real := real) () : SailM Unit) = userBody := by
  simp only [__InstructionExecute, userBody, userPrefix, userFetchAddr, userMid, userEnd,
    bind_assoc, pure_bind, branch_bind]
  rfl

/-- The whole cycle from its parts. `v`, `q`, `f` come from the fetch side, `back` from the
handler. -/
theorem assembled {real : Type} [SailReal real] {u v q f : State} {R : Regs}
    {drawn : __InstrEnc × BitVec 32} {pc : BitVec 64}
    (h1 : userPrefix u = .ok drawn v) (h2 : userFetchAddr v = .ok pc q)
    (fetch : __FetchInstr pc q = .ok (.__A64, eretWord) f)
    (el : f.regs.PSTATE.EL = 2#2) (nrw' : f.regs.PSTATE.nRW = 0#1)
    (bt : f.regs.PSTATE.BTYPE = 0#2) (aa64 : featureAt f.regs .FEAT_AA64EL0 = true)
    (see : Register.SEE.get f.regs < 203)
    (emu : Register.__emulator_termination_opcode.get f.regs = none)
    (pmu : countersOff f.regs = true) (spe : ProfilingOff (beforeDecode f.regs))
    (awake : haltedAt (beforeDecode f.regs) = false)
    (back : Returns f R) (user : R.PSTATE.EL = 0#2) :
    ∃ t, (eretPrefix real u ∧ executesInstruction real u t ∧ t.regs.PSTATE.EL = 0#2) ∧
      t.regs = R ∧ t.mem = f.mem := by
  obtain ⟨m, h3, like⟩ := mid_run emu pmu spe
  have mr : m.regs = beforeDecode f.regs := like.regs
  obtain ⟨y, t, h4, pmu', h5, tr, tm⟩ := back { m with regs := Register.SEE.set 203 m.regs }
    ⟨congrArg (Register.SEE.set 203) mr, like.mem, like.tags, like.events⟩
  have halt : Halted () m = .ok false m := by
    rw [halt_run, mr, awake]
  have decoded : (__DecodeExecute (real := real) .__A64 eretWord : SailM Unit) m = .ok () y := by
    exact decoded_run (by rw [mr]; exact el) (by rw [mr]; exact nrw') (by rw [mr]; exact bt)
      (by rw [mr]; exact aa64) (by rw [mr]; exact see) halt h4
  refine ⟨t, ⟨⟨drawn, v, _, _, f, m, y, h1, h2, fetch, h3, decoded,
    fun h hh => ?_⟩, ?_, by rw [tr]; exact user⟩, tr, tm⟩
  · rw [halt] at hh; cases hh
  · unfold executesInstruction
    rw [split_run]
    unfold userBody
    exact bind_ok h1 (bind_ok (a := ()) (t := y) (tryOk (bind_ok h2
      (bind_ok fetch (bind_ok h3 (bind_ok decoded
      (event_run _ y pmu')))))) h5)

/-! ### `Returns` from closed checks

A concrete machine shows `Returns` by computation: run the handler and the end of the cycle and
compare. The checks below name no model function, so a program only needs this module. -/

/-- The ERET handler of the model. -/
def handler : SailM Unit := execute_aarch64_instrs_branch_unconditional_eret false true

/-- The run did not raise. -/
def ran {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : Bool :=
  match r with | .ok _ _ => true | .error _ _ => false

/-- The state a run ends in. -/
def after {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : State :=
  match r with | .ok _ t => t | .error _ t => t

theorem ok_of_ran {r : EStateM.Result (Sail.Error exception) State Unit} (h : ran r = true) :
    r = .ok () (after r) := by
  cases r with
  | ok a t => rfl
  | error e t => cases h

/-- The checks on one start state `m` of the handler. -/
structure Checked (m : State) (R : Regs) : Prop where
  handled : ran (handler m) = true
  counters : countersOff (after (handler m)).regs = true
  ended : ran (userEnd (after (handler m))) = true
  regs : (after (userEnd (after (handler m)))).regs = R
  mem : (after (userEnd (after (handler m)))).mem = m.mem

theorem returns_of_checks {f : State} {R : Regs}
    (h : ∀ m : State, m.regs = beforeEret f.regs → Checked m R) : Returns f R := by
  intro m like
  have c := h m like.regs
  exact ⟨_, _, ok_of_ran c.handled, c.counters, ok_of_ran c.ended, c.regs,
    c.mem.trans like.mem⟩

end IsaWitness.Release.Export.KernelReturn
