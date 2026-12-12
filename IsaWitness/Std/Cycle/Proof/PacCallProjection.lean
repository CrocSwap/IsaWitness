/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.PacCheckProjection
public import IsaWitness.Std.Cycle.Proof.PacEl3Projection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D381/A40 PacCheckProjection, final: the `Call.pac` obligation with no PAC premise

l4-fidelity's `pacTrapEL3_projection` discharges the EL3 premise `PacEl3TrapP` (`pacEl3TrapP_holds`). So the PAC call
obligation of `error_projection` holds at `ExecInvP` under the gap context alone (`pac_call_runOK2P`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The projected EL3 PAC trap holds. -/
theorem pacEl3TrapP_holds (W : Footprint) (sX : State) : PacEl3TrapP W sX := by
  intro t ht h3a _
  obtain ⟨out, hrun, ready, proj⟩ := pacTrapEL3_projection ht h3a
  rw [hrun]
  refine (runOK2_user _ out).2 ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact fun _ => ⟨ready, proj⟩

/-- **PacCheckProjection.** -/
theorem pac_call_runOK2P {W : Footprint} {sX u : State} (hC : GapCtx W sX) (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hs : ExecInvP W sX u) (op : PacOp) :
    RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) ((Call.pac op).run u) :=
  pac_runOK2P hC hWd hRC hs (pacEl3TrapP_holds W sX) op

end
end IsaWitness.Std.Cycle.Proof
