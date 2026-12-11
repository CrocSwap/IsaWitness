/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import Sail.AbstractRealRat

/-!
# S3 ESB wiring: satisfiability

At the ADD (immediate) pilot's mapped reference state the S3 base hypotheses, the real-run chain `ReachExec`, the
three ESB facts at the cycle start and the empty-footprint call invariant `ExecInvW [] sX sX` hold together: the full
hypothesis sets of `esbCallFacts_reachExec` and `esbCallFacts_execInvW` (with `W = []`, `u = sX`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000

private theorem wEsbFacts : EsbCallFacts (witState witMemMapped).regs := by
  unfold EsbCallFacts
  decide +kernel

public section

set_option maxHeartbeats 400000 in
/-- **Satisfiability of the ESB wiring steps.** -/
theorem s3_esbWiring_sat :
    ∃ inv s c acc sF sX drawn w, S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧ EsbCallFacts s.regs ∧
      (∀ l ∈ ([] : Footprint), l ∈ s3DataLocs) ∧
      (∀ l ∈ ([] : Footprint), UserView.LocAlg.overlap (.pstate .A) l = false) ∧
      ExecInvW [] sX sX := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, _, _, _, d, _, hDraws, hPend, hPref, hAddr, hPcAddr,
    hFetch, hClass, _, hMid, _⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  have hchk : wResetCheck = true := by decide +kernel
  unfold wResetCheck at hchk
  rw [hDraws] at hchk
  simp only [hPend] at hchk
  have hbt : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false := by
    simpa using hchk
  have hreset := resetCheck_noop s1 hbt
  rw [hPcAddr] at hAddr hFetch
  have hReach : ReachExec (witState witMemMapped) sFetch sMidPre drawn _ :=
    ⟨sAddr, ⟨req, s0, s1, s1, sPref, hDraws, hPend, hreset, hPref, hAddr⟩, hFetch, hMid⟩
  have hInv := (reachExec_execInv_base wS3HypBase hReach).1
  exact ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, sFetch, sMidPre, drawn, _, wS3HypBase, hReach,
    wEsbFacts, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    hInv, rfl⟩

end


end IsaWitness.Std.Cycle.Proof
