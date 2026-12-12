/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem barrier_projection {W : Footprint} {sX u : State} {E : State → Prop}
    (h : ExecInvP W sX u) (b : Barrier) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX) E ((Call.barrier b).run u) ∧
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E ((Call.barrier b).run u) := by
  simp only [Call.run]
  exact ⟨(runOK2_ok () _).2 (execInvP_same (s := u) rfl rfl rfl h), (runOK2_ok () _).2 trivial⟩

theorem barrierExt_projection {W : Footprint} {sX u : State} {E : State → Prop}
    (h : ExecInvP W sX u) (b : Barrier) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX) E ((Call.barrierExt b).run u) ∧
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E ((Call.barrierExt b).run u) := by
  simp only [Call.run]
  exact ⟨(runOK2_ok () _).2 (execInvP_same (s := u) rfl rfl rfl h), (runOK2_ok () _).2 trivial⟩

end
end IsaWitness.Std.Cycle.Proof
