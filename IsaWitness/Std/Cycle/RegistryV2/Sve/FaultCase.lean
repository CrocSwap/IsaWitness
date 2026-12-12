/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultChecks
public import IsaWitness.Std.Cycle.RegistryV2.Sve.BoundPolicy
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteCallBound
import IsaWitness.Std.Cycle.Proof.Sve.DropFinalFacts
import IsaWitness.Std.Cycle.Proof.Sve.DropFinalRun
import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem frame_shape {k : Key model} (e : Entry k) :
    ∃ (ws : List Loc) (cs : List CallKind), faultFrame e = execWritesFp (ws ++ callWrites cs) ∧
      ∀ l ∈ ws, l ∈ Cycle.takenLocs := by
  refine ⟨e.program.writes.filter (fun l => decide (l ∈ s3DataLocs)), [], ?_, ?_⟩
  · rw [show callWrites [] = [] from rfl, List.append_nil]
    rfl
  · intro l hl
    rw [← censusLocs_eq_taken]
    exact List.mem_append_left _ (of_decide_eq_true (List.mem_filter.mp hl).2)

private theorem raise_safe {W : Footprint} {sX : State} (e : exception) (u : State)
    (hrk : RaiseKind.of e ∈ seeFreeKinds) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W sX t)
      (.error (.User e) u : EStateM.Result _ State Unit) := by
  simp only [seeFreeKinds, List.mem_cons, List.not_mem_nil, or_false] at hrk
  rcases hrk with hU | hT | hP
  · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hU]) hI
  · have he : e = .Error_ExceptionTaken () := by cases e <;> simp [RaiseKind.of] at hT; rfl
    subst he
    unfold RunOK2
    refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
    simp only [IsExceptionTaken, ↓reduceIte]
    exact fun hne => absurd ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0 hne
  · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI

/-- An error of the original case has exactly the state certified by the
exception path. No terminal write is erased from successful execution. -/
public theorem case_failure {k : Key model} {e : Entry k} (hit : lookup inventory k = some e)
    (effects : Effects e.program) (hc : census k e) (hd : draws k e)
    (c : Case e.program.Fields) (member : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields)
    {sX s t : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (start : ExecInvW (faultFrame e) sX s)
    {err : Sail.Error exception} (hRun : (c.prog real x).run s = .error err t) :
    RunOK (ExecW sX) (fun u => u.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone (faultFrame e) sX u)
      (.error err t : EStateM.Result _ State Unit) := by
  obtain ⟨_, kinds, hw⟩ := faultChecks k e hit
  obtain ⟨hData, hView, hRaises, hArgs, _⟩ := hc c member real x
  have sets := censusSets_of_writes (W := faultFrame e)
    (Prog.writes_filter (Prog.dropFinal_writes (effects.writes c member real x)) hData)
    (fun _ h => List.mem_insert_of_mem h) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [← Prog.dropFinal_error hRun]
  refine prog_runOK_execInvTS_sets (Term := fun _ => False) (Q := @CensusEncQSve)
    sX (faultFrame e) hw.2.1 ?_ (fun _ _ _ _ _ ht => ht.elim) raise_safe _
    (Prog.dropFinal_view (Prog.viewQuietTS_of_viewQuiet hView)) sets
    (Prog.dropFinal_calls (effects.calls c member real x)) (Prog.dropFinal_raises hRaises)
    (Prog.dropFinal_draws (hd c member real x)) (Prog.dropFinal_args hArgs) s start
  intro α call u hk hi hq _
  exact runOK2_weaken_taken (fun _ h _ => h) <|
    sveCall_runOK2 hw ha64 hB hM hi call (kinds _ hk) hq
      (fun op h => el3Traps_of_gapFp op (frame_shape e) hw hw.2.1 ha64 hi h)

end IsaWitness.Std.RegistryV2.Sve
