/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Cycle.Interface.CycleStmt

/-!
# `ModelIface.Step.TwoRun.CycleMid`: `userMid` for one run, in sequence form (C6 2a.3, D1678)

`userMid enc w` (between the fetch and `__DecodeExecute`), when the emulator-termination check is
off, is `PMUEvent PMU_EVENT_INST_SPEC`, then the register bookkeeping `midFlags` (`__BranchTaken`,
`__ExclusiveMonitorSet := false`), the `__DefaultCond` draw (one occurrence bump at site 7631,
value `condVal`), `__SetThisInstrDetails` (`recordInstr`: `__ThisInstrEnc`, `__ThisInstr`,
`__currentCond`), then `SPEPreExecution ()` (`userMid_run`). The PMU and SPE steps are left as
model calls: their single-run anchors are `Debug.Off.pmu_quiet` / `spePre_quiet`.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.UserView.CycleExecuteFrames (midFlags recordInstr)
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]

/-- The condition `__DefaultCond enc` returns from `s`. -/
@[expose] noncomputable def condVal (enc : __InstrEnc) (s : State) : BitVec 4 :=
  match (__DefaultCond enc : SailM (BitVec 4)) s with
  | .ok c _ => c
  | .error _ _ => 0

/-- Single run: `__DefaultCond` returns `condVal` and bumps site 7631 once. -/
theorem defaultCond_run (enc : __InstrEnc) (s : State) :
    __DefaultCond enc s = .ok (condVal enc s) (bumpState 7631 s) := by
  let t := bumpState 7631 s
  have init : (do let l ← occLabel 7631; undefined_bitvector_at l 4 : SailM (BitVec 4)) s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 4) (nextLabel 7631 s) t.choiceState) t := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  have body : Runs (__DefaultCond enc) s (fun _ u => u = t) := by
    unfold __DefaultCond
    refine Runs.bind ⟨_, t, init, ?_⟩
    refine Runs.bind ?_
    apply Runs.ite
    · intro _
      refine Runs.pure ?_
      exact Runs.pure rfl
    · intro _
      refine Runs.bind ⟨t.regs.PSTATE, t, read, ?_⟩
      refine Runs.pure ?_
      apply Runs.ite
      · intro _
        exact Runs.pure rfl
      · intro _
        exact Runs.bind ⟨t.regs.PSTATE, t, read, Runs.pure rfl⟩
  obtain ⟨c, u, result, same⟩ := body
  rw [same] at result
  rw [show condVal enc s = c by simp only [condVal, result]]
  exact result

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts] in
/-- Single run: the emulator-termination check is a no-op when it is off. -/
theorem emulator_run (enc : __InstrEnc) (w : BitVec 32) (s : State)
    (h : Register.__emulator_termination_opcode.get s.regs = none) :
    __CheckForEmulatorTermination enc w s = .ok () s := by
  have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
      .ok none s := by
    change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
    rw [h]
  simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]

/-- Single run: `userMid` in sequence form (emulator check off). -/
theorem userMid_run (enc : __InstrEnc) (w : BitVec 32) (s : State)
    (h : Register.__emulator_termination_opcode.get s.regs = none) :
    userMid enc w s = EStateM.bind (PMUEvent PMU_EVENT_INST_SPEC) (fun _ u =>
      SPEPreExecution () (recordInstr (bumpState 7631 (midFlags u)) enc w
        (condVal enc (midFlags u)))) s := by
  unfold userMid
  simp only [bind, EStateM.bind, emulator_run enc w s h]
  cases hp : PMUEvent PMU_EVENT_INST_SPEC s with
  | error e u => rfl
  | ok a u =>
    have hd := defaultCond_run enc (midFlags u)
    have hw : (writeReg Register.__BranchTaken false : SailM Unit) u =
        .ok () (W Register.__BranchTaken false u) := rfl
    simp only [hw]
    have hw2 : (writeReg Register.__ExclusiveMonitorSet false : SailM Unit)
        (W Register.__BranchTaken false u) = .ok () (midFlags u) := rfl
    simp only [hw2, hd]
    rfl

section frames
omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]

/-- The public part of `userMid`'s bookkeeping for an A64 word `w`. -/
@[expose] def midRest (w : BitVec 32) (r : Regs) : Regs :=
  Register.__ThisInstr.set w (Register.__ThisInstrEnc.set .__A64
    (Register.__ExclusiveMonitorSet.set false (Register.__BranchTaken.set false r)))

/-- The footprint of `midRest`. -/
@[expose] def midRestFp : Footprint :=
  [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
    .bBitVec_32 .__ThisInstr]

theorem rm_set_set {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (a b : α) :
    (f.set k a).set k b = f.set k b := by
  funext j; simp only [RegMap.set]; by_cases hj : j = k <;> simp [hj]

theorem midRest_frames (w : BitVec 32) : midRestFp.Frames (midRest w) := by
  intro r
  simp only [midRestFp, midRest, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.__ThisInstr, Register.__ThisInstrEnc, Register.__ExclusiveMonitorSet,
    Register.__BranchTaken, Regs.ref_Bool, Regs.ref_BitVec_32, rm_set_set,
    LocAlg.regmap_set_self]

/-- Both runs write the same values (the constants and the same word `w`). -/
theorem midRest_agree (w : BitVec 32) (r r' : Regs) :
    Agree midRestFp (midRest w r) (midRest w r') := by
  intro l hl
  simp only [midRestFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp only [Loc.copy, midRest, Register.__ThisInstr, Register.__ThisInstrEnc,
      Register.__ExclusiveMonitorSet, Register.__BranchTaken, Regs.ref_Bool, Regs.ref_BitVec_32,
      rm_set_set, RegMap.set] <;>
    first | rfl | (congr 1; funext k; by_cases hk : k = _ <;> simp_all)

/-- The `__currentCond` write. -/
@[expose] def condSet (c : BitVec 4) (r : Regs) : Regs := Register.__currentCond.set c r

/-- The footprint of `condSet`. -/
@[expose] def condFp : Footprint := [.bBitVec_4 .__currentCond]

/-- `userMid`'s state before `SPEPreExecution`, from the state after the PMU event. -/
@[expose] def midState (w : BitVec 32) (u : State) (c : BitVec 4) : State :=
  { u with regs := condSet c (midRest w u.regs), choiceOcc := (bumpState 7631 u).choiceOcc }

theorem cond_frames (c : BitVec 4) : condFp.Frames (condSet c) := by
  intro r
  simp only [condFp, condSet, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.__currentCond, Regs.ref_BitVec_4]
  have h : (r.bank_BitVec_4.set .__currentCond c).set .__currentCond
      (r.bank_BitVec_4 .__currentCond) = r.bank_BitVec_4 := by
    funext k; simp only [RegMap.set]; by_cases hk : k = .__currentCond <;> simp [hk]
  rw [h]

/-- `userMid`'s state before `SPEPreExecution`, as a register update and an occurrence bump. -/
theorem midState_events (w : BitVec 32) (u : State) (c : BitVec 4) :
    (midState w u c).events = u.events := rfl

theorem recordInstr_eq (u : State) (w : BitVec 32) (c : BitVec 4) :
    recordInstr (bumpState 7631 (midFlags u)) .__A64 w c = midState w u c := rfl

/-- Single run: `userMid` in sequence form, with the bookkeeping state as `midState`. -/
theorem userMid_run' [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    (w : BitVec 32) (s : State)
    (h : Register.__emulator_termination_opcode.get s.regs = none) :
    userMid .__A64 w s = EStateM.bind (PMUEvent PMU_EVENT_INST_SPEC) (fun _ u =>
      SPEPreExecution () (midState w u (condVal .__A64 (midFlags u)))) s :=
  userMid_run .__A64 w s h

/-- The drawn condition of `userMid`, from the state after the PMU event. -/
@[expose] noncomputable def midCond (u : State) : BitVec 4 := condVal .__A64 (midFlags u)
end frames

end IsaWitness.ModelIface.Step.TwoRun
