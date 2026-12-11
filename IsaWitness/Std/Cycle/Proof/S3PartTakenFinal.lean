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

/-! ## Residuals of the bound gaps (decision 145)

Each covers only what the gap closers leave open; the card rows and named exclusions keep their decision numbers:
the per-call card rows of Gaps 4/5 (decisions 111, 121), the 17 DC / IC leaves of Gap 11 (decision 123), burn-5's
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

/-- Gap 11 residual: the translating DC / IC leaves (decision 123). -/
abbrev DcLeavesRes : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX →
    (∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf) ∧ (∀ leaf ∈ dcZeroLeaves, SysLeafOK W sX leaf)

/-- Gap 11T residual: burn-5's `SysGen.sys_writePState_runOK2`. -/
abbrev WritePStateRes : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
    ExecInvW W sX u → PStateFieldScope field u →
    RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u)

/-- Gap 11R residual: pipeline's `sysRegRead_gt` / `sysRegWrite_gt`. -/
abbrev SysRegDispatchRes : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX

/-- Gap 12T residual (`ESB` hint), narrowed: only the three ESB register facts at the call state. The run itself
is `hintEsbCall_runOK2` (S3EsbMain). The facts come from the fetched `ESB` word (`S3HypBase.esbCfg`,
`esbCallFacts_reachExec`, `esbCallFacts_execInvW`); that link is word-scoped (Q12d), not form-local. -/
abbrev EsbHintRes : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}, GapCtx W sX → ExecInvW W sX u →
    PartTakenQ u (.userSys (.hint .SystemHintOp_ESB)) → EsbCallFacts u.regs

/-- **S3 part-taken at `PartTakenQ`** (decision 145 binding). Bound: Gaps 3, 4, 5 (`.write`, `.writeP`, `.writePO`),
6, 7, 8, 9, 11, 11R, 11T, 12, 12T, 13, 14, 15 and `el3Traps`. Still open (ct-1's or unbound): `census`,
`drawsSafe`, the `seeRetryInv` residuals `ModelCallsNoSee` / `HeavyFormsSeeFree` (decisions 134, 139, 144), `timedWaitArgs` (only `waitStateLocs ⊆ W`, decision 147); plus the residuals above. -/
theorem s3_partTaken_final :
    type_of% (fun census drawsSafe (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (memRes : MemCallRes) timedWaitArgs (dcRes : DcLeavesRes) (psRes : WritePStateRes)
        (dispRes : SysRegDispatchRes) (esbRes : EsbHintRes) =>
      s3_partTaken_of_gaps2 (Q := @PartTakenQ) (census := census) (drawsSafe := drawsSafe)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link hMNS hHeavy H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun hsee hEI) (excArgs := excArgs_gap) (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI =>
          memReadArgs_of_gapCtx hC hB hI (memRes hC hI).1 (memRes hC hI).2.1 (memRes hC hI).2.2.1)
        (memStoreArgs := fun hC hW ha64 hB hI =>
          ⟨memWriteArgs_of_gapCtx hW ha64 hC hB hI (memRes hC hI).2.2.2.1,
           memWritePArgs_of_gapCtx hW ha64 hC hB hI (memRes hC hI).2.2.2.2,
           fun _ _ _ _ _ _ hQ => (writePO_absurd hQ).elim⟩)
        (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ)
        (memExclusiveArgs := fun va size _ => memExclusiveArgs_gap va size) (memGcsGuard := memGcsGuard_gap)
        (memOpenKinds := fun _ => memOpenKinds_gap) (timedWaitArgs := timedWaitArgs)
        (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ (dcRes hC).1 (dcRes hC).2)
        (sysCallsT := sysCallsT_of_writePState psRes)
        (sysRegCallsT := sysRegCallsT_of_dispatchQ dispRes)
        (userSysOtherCalls := userSysOtherCalls_gap)
        (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hQ => by
          by_cases hE : op = .hint .SystemHintOp_ESB
          · subst hE; obtain ⟨hA, hV, hInt⟩ := esbRes hC hI hQ; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
          · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ
              (fun f o hQ' => sysCallsT_of_writePState psRes f o hC hI hQ') (fun h => absurd h hE))
        (debugCalls := fun op _ => debugCalls_gap op) (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ)
        (otherCalls := fun hC hW hWd ha64 hI hT => otherCalls_gap hC hW hWd ha64 hI hT)) :=
  fun census drawsSafe hMNS hHeavy memRes timedWaitArgs dcRes psRes dispRes esbRes =>
    s3_partTaken_of_gaps2 (Q := @PartTakenQ) (census := census) (drawsSafe := drawsSafe)
      (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link hMNS hHeavy H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun hsee hEI) (excArgs := excArgs_gap) (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
      (memReadArgs := fun hC hB hI =>
        memReadArgs_of_gapCtx hC hB hI (memRes hC hI).1 (memRes hC hI).2.1 (memRes hC hI).2.2.1)
      (memStoreArgs := fun hC hW ha64 hB hI =>
        ⟨memWriteArgs_of_gapCtx hW ha64 hC hB hI (memRes hC hI).2.2.2.1,
         memWritePArgs_of_gapCtx hW ha64 hC hB hI (memRes hC hI).2.2.2.2,
         fun _ _ _ _ _ _ hQ => (writePO_absurd hQ).elim⟩)
      (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ)
      (memExclusiveArgs := fun va size _ => memExclusiveArgs_gap va size) (memGcsGuard := memGcsGuard_gap)
      (memOpenKinds := fun _ => memOpenKinds_gap) (timedWaitArgs := timedWaitArgs)
      (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
        sysCalls_gap op hC hNT hW hWd ha64 hI hQ (dcRes hC).1 (dcRes hC).2)
      (sysCallsT := sysCallsT_of_writePState psRes)
      (sysRegCallsT := sysRegCallsT_of_dispatchQ dispRes)
      (userSysOtherCalls := userSysOtherCalls_gap)
      (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hQ => by
        by_cases hE : op = .hint .SystemHintOp_ESB
        · subst hE; obtain ⟨hA, hV, hInt⟩ := esbRes hC hI hQ; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
        · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ
            (fun f o hQ' => sysCallsT_of_writePState psRes f o hC hI hQ') (fun h => absurd h hE))
      (debugCalls := fun op _ => debugCalls_gap op) (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ)
      (otherCalls := fun hC hW hWd ha64 hI hT => otherCalls_gap hC hW hWd ha64 hI hT)

end

end IsaWitness.Std.Cycle.Proof
