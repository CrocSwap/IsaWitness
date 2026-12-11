/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-! # SYS dispatch (`AArch64_AutoGen_SysOpsWrite`): shared evaluation steps

The per-operation lemmas (`S3SysOpsWT1a`..`d`) evaluate an operation body at an EL0 call state by its outer binds
only (`bind_ok`, one register read or feature query per step), then take the EL0 test (`ite_throw_pos`), or a
feature gate whose both arms raise (`ite_either`). The continuation past the taken branch is never unfolded. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- The instruction-start state's EL, read at any strong call state: EL0. -/
theorem el0_of_strong {s : State} (h : ExecInvW W sX s) : s.regs.PSTATE.EL = 0#2 :=
  ((cycleExecReady_iff s).1 h.1.1.1).1.user.el0

/-- The EL0 test, in the form an evaluated body states it. -/
theorem el0_beq {s : State} (h : s.regs.PSTATE.EL = 0#2) : ((Register.PSTATE.get s.regs).EL == 0#2) = true := by
  rw [show Register.PSTATE.get s.regs = s.regs.PSTATE from rfl, h]; rfl

/-- An op that ends in `Error_Undefined` at the unchanged state is `Ps`. -/
theorem ps_undef {α : Type} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → m s = .error (.User (.Error_Undefined ())) s) : Ps W sX m := fun s hs => by
  show RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s)
  rw [h s hs]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

/-- One outer bind step; the continuation is left abstract. -/
theorem bind_ok {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} {v : α} (h : x s = .ok v s) :
    (x >>= f) s = f v s := by
  show EStateM.bind x f s = _
  unfold EStateM.bind; rw [h]

theorem ite_throw_pos {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {s : State} {e : Error exception}
    (hc : c) (ha : a s = .error e s) : (if c then a else b) s = .error e s := by
  rw [if_pos hc]; exact ha

theorem ite_either {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {s : State} {e : Error exception}
    (ha : a s = .error e s) (hb : b s = .error e s) : (if c then a else b) s = .error e s := by
  split <;> assumption

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

