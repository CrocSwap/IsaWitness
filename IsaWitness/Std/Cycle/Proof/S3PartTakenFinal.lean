module
public import IsaWitness.Std.Cycle.Proof.S3GapOpenKinds
public import IsaWitness.Std.Cycle.Proof.S3GapDebug
public import IsaWitness.Std.Cycle.Proof.S3GapExclusive
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
public import IsaWitness.Std.Cycle.Proof.S3FailDsbGap
public import IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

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
theorem userSysOtherCalls_gap {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp) (_hC : GapCtx W sX)
    (hne : ∀ tw, op ≠ .timedWait tw) (hnt : ¬ PartTakenTerm (Call.userSys op)) (_hW : WriteFpOK W)
    (_hWd : W.Pairwise Exception.Disj) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (_hB : DataMemoryBacked sX)
    (_hInt : UserView.CycleInterruptEntryConfig u.regs) (_hI : ExecInvW W sX u)
    (hQ : PartTakenQ u (Call.userSys op)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u) := by
  cases op with
  | dcZva t => exact absurd hQ (by simp [PartTakenQ])
  | timedWait tw => exact absurd rfl (hne tw)
  | _ => exact absurd trivial hnt

/-- **S3 part-taken at `PartTakenQ`.** The hypotheses are exactly the still-open gaps of `s3_partTaken_of_gaps2`
(census, drawsSafe, seeRetryInv, memReadArgs, memStoreArgs,
timedWaitArgs, sysCalls, sysCallsT, sysRegCallsT, hintWaitArgs, userSysCallsT,
otherCalls), each at `Q := PartTakenQ`. -/
theorem s3_partTaken_final :
    type_of% (fun census drawsSafe seeRetryInv memReadArgs memStoreArgs
        timedWaitArgs sysCalls sysCallsT sysRegCallsT hintWaitArgs userSysCallsT
        otherCalls =>
      s3_partTaken_of_gaps2 (Q := @PartTakenQ) (census := census) (drawsSafe := drawsSafe)
        (seeRetryInv := seeRetryInv) (excArgs := excArgs_gap) (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := memReadArgs) (memStoreArgs := memStoreArgs) (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ)
        (memExclusiveArgs := fun va size _ => memExclusiveArgs_gap va size) (memGcsGuard := memGcsGuard_gap)
        (memOpenKinds := fun _ => memOpenKinds_gap) (timedWaitArgs := timedWaitArgs) (sysCalls := sysCalls)
        (sysCallsT := sysCallsT) (sysRegCallsT := sysRegCallsT) (hintWaitArgs := hintWaitArgs)
        (userSysOtherCalls := userSysOtherCalls_gap) (userSysCallsT := userSysCallsT)
        (debugCalls := fun op _ => debugCalls_gap op) (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ) (otherCalls := otherCalls)) :=
  fun census drawsSafe seeRetryInv memReadArgs memStoreArgs
      timedWaitArgs sysCalls sysCallsT sysRegCallsT hintWaitArgs userSysCallsT
      otherCalls =>
    s3_partTaken_of_gaps2 (Q := @PartTakenQ) (census := census) (drawsSafe := drawsSafe)
      (seeRetryInv := seeRetryInv) (excArgs := excArgs_gap) (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
      (memReadArgs := memReadArgs) (memStoreArgs := memStoreArgs) (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ)
      (memExclusiveArgs := fun va size _ => memExclusiveArgs_gap va size) (memGcsGuard := memGcsGuard_gap)
      (memOpenKinds := fun _ => memOpenKinds_gap) (timedWaitArgs := timedWaitArgs) (sysCalls := sysCalls)
      (sysCallsT := sysCallsT) (sysRegCallsT := sysRegCallsT) (hintWaitArgs := hintWaitArgs)
      (userSysOtherCalls := userSysOtherCalls_gap) (userSysCallsT := userSysCallsT)
      (debugCalls := fun op _ => debugCalls_gap op) (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ) (otherCalls := otherCalls)

end

end IsaWitness.Std.Cycle.Proof
