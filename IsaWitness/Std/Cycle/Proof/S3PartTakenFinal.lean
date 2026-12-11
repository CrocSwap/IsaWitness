module
public import IsaWitness.Std.Cycle.Proof.S3GapOpenKinds
public import IsaWitness.Std.Cycle.Proof.S3GapDebug
public import IsaWitness.Std.Cycle.Proof.S3GapExclusive
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
public import IsaWitness.Std.Cycle.Proof.S3FailDsbGap
public import IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
public import IsaWitness.Std.Cycle.Proof.S3OtherCalls
public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
/-! # `PartTaken` at `PartTakenQ`: the assembled S3 part-taken theorem

`s3_partTaken_of_gaps2` (census2, the signed `PartTaken` conclusion, `GapCtx` premises; decisions 109, 117, 123)
instantiated at `Q := PartTakenQ`, with the gaps closed so far discharged (their `GapCtx` premise unused):
* Gap 3 `excArgs` and Gap 8 `memGcsGuard` (they are `PartTakenQ`'s own clauses),
* Gap 7 `memExclusiveArgs` (`memExclusiveArgs_gap`), Gap 9 `memOpenKinds` (`memOpenKinds_gap`),
  Gap 13 `debugCalls` (`debugCalls_gap`),
* Gap 6 `memAtomicArgs` (burn-5 `memAtomicArgs_of_gapCtx`, from `GapCtx.reach`),
* Gap 14 `failDsbTransaction` (modsys `failDsbTransaction_gap`),
* Gap 12 `userSysOtherCalls` (`userSysOtherCalls_gap`): its only case is `dcZva`, and `PartTakenQ` excludes it
  (decision 124: no inventory form emits `Call.userSys (.dcZva _)`).

The remaining gaps stay explicit named hypotheses of `s3_partTaken_final` (the same statement, nothing weakened);
each is bound here as its owner's lemma lands. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Gap 12 at `PartTakenQ`: a non-`timedWait`, non-terminal `userSys` call is `dcZva`, which `PartTakenQ` rules
out (decision 124). -/
theorem userSysOtherCalls_gap {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp)
    (hne : ∀ tw, op ≠ .timedWait tw) (hnt : ¬ PartTakenTerm (Call.userSys op)) (hQ : PartTakenQ u (Call.userSys op)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u) := by
  cases op with
  | dcZva t => exact absurd hQ (by simp [PartTakenQ])
  | timedWait tw => exact absurd rfl (hne tw)
  | _ => exact absurd trivial hnt

/-! ## Residuals of the bound gaps (decision 145)

Each covers only what the gap closers leave open; the card rows and named exclusions keep their decision numbers:
the per-call card rows of Gaps 4/5 (decisions 111, 121), the DC / IC translation contract and DC ZVA of Gap 11 (decisions 123, 194, 195), burn-5's
PSTATE write (11T), pipeline's register dispatch (11R; it carries `OpenRootsOK`, `UnallocOK`, `SpmOffAt`), and the
`ESB` hint case of Gap 12T (its call facts are word-scoped, decision 115 Q12d). -/

/-- Gaps 4 / 5 per-call residuals: `NoVaRangeStraddle` (decision 111) and `¬ OrderedOffHalvesP` (decision 121). -/
abbrev MemCallRes : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}, GapCtx W sX → ExecInvW W sX u →
    (∀ va n acc, PartTakenQ u (.mem (.read va n acc)) → NoVaRangeStraddle va n) ∧
    (∀ va n acc pair, PartTakenQ u (.mem (.readP va n acc pair)) → NoVaRangeStraddle va n) ∧
    (∀ va n acc pair, PartTakenQ u (.mem (.readP va n acc pair)) → ¬ OrderedOffHalvesP va n acc pair) ∧
    (∀ va n acc v, PartTakenQ u (.mem (.write va n acc v)) → NoVaRangeStraddle va n) ∧
    (∀ va n acc pair v, PartTakenQ u (.mem (.writeP va n acc pair v)) → NoVaRangeStraddle va n)

/-- Gap 11 residuals (decisions 123, 194, 195): the DC / IC translation contract (the 14 by-VA leaves are proved under
it, `DcVa.dcByVa_sysLeafOK`) and the DC ZVA leaf. DC GVA / GZVA are out of scope (`SysTagZeroScope`, decision 195). -/
abbrev DcLeavesRes : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX →
    DcVa.DcTranslateContract W sX ∧ SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc

/-- Gap 11T residual: burn-5's `SysGen.sys_writePState_runOK2`. -/
abbrev WritePStateRes : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
    ExecInvW W sX u → PStateFieldScope field u →
    RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u)

/-- Gap 11R residual: pipeline's `sysRegRead_gt` / `sysRegWrite_gt`. -/
abbrev SysRegDispatchRes : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX

end

end IsaWitness.Std.Cycle.Proof
