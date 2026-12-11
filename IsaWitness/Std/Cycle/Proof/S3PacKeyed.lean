/-
af2 (pipeline lane), against ct-1 69ae141 (branch agent-f/pac). The `.pac` clause of `otherCalls` at
ct-1's stage 3 shape:

    (∀ op, Q u (.pac op) → Loc.field .RC ∈ W →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u))

with `GapCtx W sX`, `WriteFpOK W`, `W.Pairwise Disj`, `nRW = 0`, `ExecInvW W sX u`, `EL3TrapsAt W sX` in scope.

Structure (one generic keyed-leaf lemma for the 9 leaves):
* every keyed leaf (AddPACIA/IB/DA/DB, AuthIA/IB/DA/DB, AddPACGA) is a register-reading prefix followed by
  `keyedTail k2 k3 x en tr2 tr3 body` (the model's common tail: Enable test, EL3SDD priority, EL2 / EL3
  `TrapPACUse`, else the body); `KeyedPrefix` states that prefix walk (`keyedPre` / `gaPre`, split lemmas `split_*`, runs `keyedPre_run` /
  `gaPre_run`; the three prefix lemmas);
* `runOK2_of_keyedPrefix` (proved): Enable = 0 returns unchanged; the EL3SDD throws are dead
  (`haltedAt = false`); EL2 trap -> `pacTrapEL2_taken` (proved, the S3ExcCallsRunOK takeException path);
  EL3 trap -> `PacEl3Trap` (S3PacEl3, decision 128); otherwise the body;
* bodies (S3PacBody): `AddPAC` / `ComputePAC` return with an RC-only frame; `Auth` returns RC-only or runs
  `AArch64_PACFailException` -> `pacFail_taken` (proved, EL1/EL2 entry); `execInvW_of_rcOnly` (proved) turns the
  RC-only frame plus `RC ∈ W` into `ExecInvW W sX`;
* strip: `pacStrip_runOK2` with `StripCfgAt` from `DataMemoryBacked sX`, itself from `GapCtx.reach`
  (`reachExec_execInv`), no new premise (proved);
* `PacMtxOK` (decision 133, `S3HypBase.mte4PAuth2`) for the `mtx = 1` asserts, via `pacMtxOK_gap`;
* profile: not here (S3ProfileStrong, `profile_runOK2_strong`).

Note on the per-leaf frame lemmas `CallFootprintExtraFrames.*_outside`: they frame registers outside
`memCallWrites` (all GPRs, PSTATE, ELR/ESR/SPSR/FAR, ...), on ok and error alike; they do not give "only RC
changes" on the ok path, so the RC-only write uses success projection frames instead (the `qarma3_controls`
pattern, PacCompute.lean: projection `withoutRoundConstants`).
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PacPrefix
import all IsaWitness.Std.Cycle.Proof.S3PacPrefix
import all IsaWitness.Std.Cycle.Proof.S3PacTail
public import IsaWitness.Std.Cycle.Proof.S3PacEl3
public import IsaWitness.Std.Cycle.Proof.S3PacStrip
public import IsaWitness.Std.Cycle.Proof.S3PacBody
import all IsaWitness.Std.Cycle.Proof.S3PacBody
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacEntry
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacCompute
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacCompute
import IsaWitness.Std.Kit.Tools.ProjectionFrame
import IsaWitness.Std.Arch.Translate.Internal.Draws
import all IsaWitness.Std.Cycle.Proof.S3PacEl3
import all IsaWitness.Std.Cycle.Proof.S3PacStrip
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import IsaWitness.Std.UserView.Cycle.Internal.CycleProof


open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

public section
/-! ## The `.pac` clause -/

/-- `DataMemoryBacked sX` from the gap context (S3 `hdataBacked`, carried by `reachExec_execInv`). -/
theorem dataMemoryBacked_of_gapCtx {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX) :
    DataMemoryBacked sX := by
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  exact (reachExec_execInv H hReach).2.1

/-- **The `.pac` clause of `otherCalls`** (stage 3 shape): strip from `GapCtx`, the 9 keyed leaves through
`runOK2_of_keyedPrefix`, the EL3 trap from `EL3TrapsAt` (decision 128). -/
theorem otherCalls_pac {W : Footprint} {sX u : IsaWitness.Std.State} (hC : GapCtx W sX) (hW : WriteFpOK W)
    (hWd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hT : EL3TrapsAt W sX) (op : PacOp) (_hQ : PartTakenQ u (.pac op)) (hRC : Loc.field .RC ∈ W) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u) := by
  have hB : DataMemoryBacked sX := dataMemoryBacked_of_gapCtx hC
  have hP : PacEl3Trap W sX := pacEl3Trap_of_el3TrapsAt hW ha64 hT
  have hM : PacMtxOK sX.regs := pacMtxOK_gap hC
  cases op with
  | strip p d => exact pacStrip_runOK2 (hB.cfg _) hI d
  | add k p m =>
    exact runOK2_of_keyedPrefix hW ha64 hI hP (keyedPrefix_add hI k p m)
      (fun t ht _ => runOK2_of_rcFramed hWd hRC ht (addPAC_rcFramed p m _ _ hB ht.1.1 (pacMtxOK_of_execInvW ht hM)))
  | auth k p m c =>
    refine runOK2_of_keyedPrefix hW ha64 hI hP (keyedPrefix_auth hI k p m c) (fun t ht _ => ?_)
    rcases auth_rcFramed (E := ExcTakenDone W sX) p m (pacKeyBits k u.regs) k.isData k.keyNum c hB ht.1.1
        (pacMtxOK_of_execInvW ht hM)
        (fun t1 hr hm htg code => pacFail_taken hW ha64 (execInvW_of_rcOnly hWd hRC ht hr hm htg) code)
      with hOk | ⟨final, hrun, hDone⟩
    · exact runOK2_of_rcFramed hWd hRC ht hOk
    · rw [hrun]
      exact (runOK2_user _ _).2 ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using callTaken_of_done hDone⟩
  | addGeneric x y =>
    exact runOK2_of_keyedPrefix hW ha64 hI hP (keyedPrefix_ga hI x y)
      (fun t ht _ => runOK2_of_rcFramed hWd hRC ht (gaBody_rcFramed x y _ t))

/-! ## Satisfiability -/

/-- The hypotheses of `keyedTail_runOK2` / `runOK2_of_keyedPrefix` (`WriteFpOK W`, `nRW = 0`, `ExecInvW W sX t`,
`PacEl3Trap W sX`) hold together on the pilot state with `W = [SEE]` (`PacEl3Trap` from `EL3TrapsAt`, itself from
`el3Traps_of_gapFp`). -/
theorem s3_pacKeyed_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX sX ∧ EL3TrapsAt W sX ∧ PacEl3Trap W sX := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hF : ∃ (ws : List Loc) (cs : List CallKind),
      [Loc.bInt .SEE] = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs :=
    ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil⟩
  have hD : [Loc.bInt .SEE].Pairwise Exception.Disj := List.pairwise_singleton _ _
  have hT : EL3TrapsAt [.bInt .SEE] (witState witMemMapped) := by
    unfold EL3TrapsAt
    exact fun t e ht h => el3Traps_of_gapFp e hF hW hD ha64 ht h
  exact ⟨_, _, hW, ha64, hStart, hT, pacEl3Trap_of_el3TrapsAt hW ha64 hT⟩

end

end IsaWitness.Std.Cycle.Proof
