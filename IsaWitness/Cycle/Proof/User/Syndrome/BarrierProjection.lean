/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `BarrierProjection` — barrier calls preserve `ExecInvP` -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

theorem barrier_projection {I : State → Prop} {sX u : State} {E : State → Prop}
    (h : ExecInvP I sX u) (b : Barrier)
    (hSame : ∀ {t : State}, t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → I u → I t) :
    RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX) E ((Call.barrier b).run u) ∧
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E ((Call.barrier b).run u) := by
  simp only [Call.run, RunOK2]
  exact ⟨execInvP_same (s := u) rfl (fun hi => hSame rfl rfl rfl hi) h, trivial⟩

theorem barrierExt_projection {I : State → Prop} {sX u : State} {E : State → Prop}
    (h : ExecInvP I sX u) (b : Barrier)
    (hSame : ∀ {t : State}, t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → I u → I t) :
    RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX) E ((Call.barrierExt b).run u) ∧
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E ((Call.barrierExt b).run u) := by
  simp only [Call.run, RunOK2]
  exact ⟨execInvP_same (s := u) rfl (fun hi => hSame rfl rfl rfl hi) h, trivial⟩

end IsaWitness.Cycle.Proof.User.Syndrome
