/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome

/-!
# S3: the `sysRegCallsT` (Gap 11R) and `sysCallsT` (Gap 11T) closers (decision 142)

Chain: binder → `perfOffAt_of_gapCtx` / `el3SysTrap_of_gapCtx` (S3SysRegPremises) → pipeline's dispatch
(`sysRegRead_gt` / `sysRegWrite_gt`: `AArch64_SysRegRead/Write` → `AArch64_AutoGen_*` per encoding → root) →
burn-5's `SysGen.okS.<root>`; and burn-5's `SysGen.sys_writePState_runOK2` for 11T.

The dispatch and PSTATE lemmas are not on port yet. They enter here in their exact shape: pipeline's
`GT W sX m = G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m`, written unfolded, so
`sysRegRead_gt .. : GT ..` is accepted by definitional equality. Their post `ExcTakenDone` is weakened to `CallTaken`
(left disjunct).

Scope premises the binder does not give yet (boss, decision pending):
* `SysRegTScope op`: `0 ≤ t ≤ 31` for `.read` / `.write` (the form passes `rt.toNat`, `rt : BitVec 5`);
* `PStateFieldScope field u`: burn-5's field condition (the MSR-immediate form only reaches `SSBS`, `DIT`, `TCO`,
  `DAIFSet`, `DAIFClr` and, behind `featureGate .FEAT_SME`, the `SVCR*` fields).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- pipeline's `GT W sX m`, unfolded. -/
def SysGT (W : Footprint) (sX : IsaWitness.Std.State) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- The register index of a terminal `MRS` / `MSR` call is a GPR number. -/
def SysRegTScope : SysOp → Prop
  | .read _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | .write _ _ _ _ _ t => 0 ≤ t ∧ t ≤ 31
  | _ => True

/-- burn-5's field condition of `SysGen.sys_writePState_runOK2`. -/
abbrev PStateFieldScope (field : PSTATEField) (u : IsaWitness.Std.State) : Prop :=
  field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] ∨
    featureAt u.regs .FEAT_SME = true

/-- **Scope exclusion (decision 159).** The `MSR` (register) encodings, in the model's order
`(op0, op1, CRn, CRm, op2)`, of `SVCR`, `POR_EL0`, `SCXTNUM_EL0` and `DBGDTRTX_EL0`. Enabled at EL0 (`FEAT_SME`,
`FEAT_S1POE`, `SCTLR_EL1.EnSCXT = 1`, `MDSCR_EL1.TDCC = 0`), their handlers write registers outside the S3 data
locations, and the theorem's hypotheses do not pin those enables. -/
def SysRegWriteExcluded (op0 op1 crn crm op2 : Int) : Prop :=
  (op0, op1, crn, crm, op2) ∈ [((3 : Int), (3 : Int), (4 : Int), (2 : Int), (2 : Int)), (3, 3, 10, 2, 4),
    (3, 3, 13, 0, 7), (2, 3, 0, 5, 0)]

/-- The run-level scope of a system-register call: a write is not to an excluded encoding. -/
def SysRegCallScope : SysOp → Prop
  | .write op0 op1 crn crm op2 _ => ¬ SysRegWriteExcluded op0 op1 crn crm op2
  | _ => True

/-- The dispatch facts the closer consumes: pipeline's `sysRegRead_gt` / `sysRegWrite_gt` conclusions, writes outside
the excluded encodings. -/
def SysRegDispatchOK (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ¬ SysRegWriteExcluded op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))

/-- **Gap 11R closer.** The binder's statement of `sysRegCallsT`, given the dispatch facts and the `t` scope. -/
theorem sysRegCallsT_gap {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp)
    (hT : PartTakenTerm (Call.sys op)) (hne : ∀ f o, op ≠ .writePState f o)
    (hI : ExecInvW W sX u) (hDisp : SysRegDispatchOK W sX) (ht : SysRegTScope op) (hx : SysRegCallScope op) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) := by
  cases op with
  | read op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h) (hDisp.1 op0 op1 crn crm op2 t ht u hI)
  | write op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h) (hDisp.2 op0 op1 crn crm op2 t ht hx u hI)
  | writePState f o => exact absurd rfl (hne f o)
  | _ => exact absurd hT (by unfold PartTakenTerm; exact id)

/-- **Gap 11T closer.** The binder's statement of `sysCallsT`, given burn-5's `sys_writePState_runOK2` (as `hPS`)
and the field scope. -/
theorem sysCallsT_gap {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4)
    (hI : ExecInvW W sX u)
    (hPS : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → PStateFieldScope field u →
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u))
    (hF : PStateFieldScope field u) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u) :=
  runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h) (hPS field operand hI hF)

/-- 11R in the full binder shape of `S3PartTakenCensus.sysRegCallsT`, with the open facts as the trailing
hypotheses (`hDisp`, then the `t` scope from `Q` once decided). -/
theorem sysRegCallsT_of_dispatch {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    (hDisp : ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
      sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX)
    (hScope : ∀ {u : IsaWitness.Std.State} (op : SysOp), Q u (.sys op) → SysRegTScope op ∧ SysRegCallScope op) :
    ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → Q u (.sys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) :=
  fun op hC hT hne hW hD ha64 _ _ _ hI hQ =>
    sysRegCallsT_gap op hT hne hI (hDisp hC hW hD ha64) (hScope op hQ).1 (hScope op hQ).2


/-! ## At `Q := PartTakenQ` (decision 143): the scopes come from `Q` -/

theorem sysRegTScope_of_partTakenQ {u : IsaWitness.Std.State} (op : SysOp) (hQ : PartTakenQ u (.sys op)) :
    SysRegTScope op := by
  cases op <;> first | exact trivial | exact hQ

theorem pStateFieldScope_of_partTakenQ {u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4)
    (hQ : PartTakenQ u (.sys (.writePState field operand))) : PStateFieldScope field u := hQ

/-- **Gap 11T at `PartTakenQ`**, in the binder shape of `sysCallsT`, from burn-5's `sys_writePState_runOK2` (`hPS`). -/
theorem sysCallsT_of_writePState
    (hPS : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → PStateFieldScope field u →
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u)) :
    ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      GapCtx W sX → ExecInvW W sX u → PartTakenQ u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u) :=
  fun field operand _ hI hQ => sysCallsT_gap field operand hI hPS (pStateFieldScope_of_partTakenQ field operand hQ)

/-- **Gap 11R at `Q ∧ S`** (decision 160, `gaps2_scoped`), in the binder shape of `sysRegCallsT`, from pipeline's
dispatch (`hDisp`): the `t` scope comes from `PartTakenQ`, the excluded encodings from the run scope `S` (`hS`). -/
theorem sysRegCallsT_of_dispatchQS {S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    (hDisp : ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
      sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX)
    (hS : ∀ {u : IsaWitness.Std.State} (op : SysOp), S u (.sys op) → SysRegCallScope op) :
    ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u →
      (PartTakenQ u (.sys op) ∧ S u (.sys op)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) :=
  sysRegCallsT_of_dispatch (Q := fun u c => PartTakenQ u c ∧ S u c) hDisp
    (fun op hQ => ⟨sysRegTScope_of_partTakenQ op hQ.1, hS op hQ.2⟩)

end

end IsaWitness.Std.Cycle.Proof
