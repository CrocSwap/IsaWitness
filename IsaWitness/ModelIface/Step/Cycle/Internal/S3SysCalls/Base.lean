/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section

/-!
# S3 SysCalls base combinators (D1029)

Shared `StepOK`-level combinators (`Ps`, `ps_undef`, `ps_ite`, `ps_bind`, `bind_ok`,
`ite_throw_pos`, `ite_either`) for 128-bit and 64-bit system-operation dispatch.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.ModelIface.Step.S3DcVa

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls

/-- `StepOK` for a system-call action at any strong state `s` (matching v10 `Ps`). -/
abbrev Ps (W : Footprint) (sX : State) (Iw E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → StepOK (ExecInvW W sX) Iw E (m s)

/-- Pure EL0 `Error_Undefined` equation (independent of `W`, `sX`, `Iw`, `E`). -/
abbrev El0Undef {α : Type} (m : SailM α) : Prop :=
  ∀ s : State, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s

theorem el0_of_strong {W : Footprint} {sX s : State} (h : ExecInvW W sX s) :
    s.regs.PSTATE.EL = 0#2 :=
  h.1.1.1.1.user.el0

theorem el0_beq {s : State} (h : s.regs.PSTATE.EL = 0#2) :
    ((Register.PSTATE.get s.regs).EL == 0#2) = true := by
  rw [show Register.PSTATE.get s.regs = s.regs.PSTATE from rfl, h]; rfl

theorem ps_undef {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hIw : ∀ v, ExecInvW W sX v → Iw v) {α : Type} {m : SailM α}
    (h : El0Undef m) : Ps W sX Iw E m := fun s hs => by
  show StepOK (ExecInvW W sX) Iw E (m s)
  rw [h s (el0_of_strong hs)]
  exact ⟨by decide, by simpa [IsExceptionTaken] using hIw s hs⟩

theorem ps_ite {W : Footprint} {sX : State} {Iw E : State → Prop} {α : Type}
    (c : Prop) [Decidable c] {p q : SailM α} (hp : Ps W sX Iw E p) (hq : Ps W sX Iw E q) :
    Ps W sX Iw E (if c then p else q) := fun s hs => by
  split
  · exact hp s hs
  · exact hq s hs

theorem ps_ite_not {W : Footprint} {sX : State} {Iw E : State → Prop} {α : Type}
    {c : Prop} [Decidable c] {p q : SailM α} (hc : ¬ c) (hq : Ps W sX Iw E q) :
    Ps W sX Iw E (if c then p else q) := by
  simp [hc]; exact hq

theorem ps_bind_readReg {W : Footprint} {sX : State} {Iw E : State → Prop} {α β : Type}
    (r : RegisterRef Regs α) {k : α → SailM β} (hk : ∀ v, Ps W sX Iw E (k v)) :
    Ps W sX Iw E (readReg r >>= k) := fun s hs =>
  hk (r.get s.regs) s hs

theorem bind_ok {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} {v : α}
    (h : x s = .ok v s) : (x >>= f) s = f v s := by
  show EStateM.bind x f s = _
  unfold EStateM.bind; rw [h]

theorem ite_throw_pos {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {s : State}
    {e : Error exception} (hc : c) (ha : a s = .error e s) :
    (if c then a else b) s = .error e s := by
  simp [hc]; exact ha

theorem ite_either {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {s : State}
    {e : Error exception} (ha : a s = .error e s) (hb : b s = .error e s) :
    (if c then a else b) s = .error e s := by
  split <;> assumption

theorem feature_run' (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := by
  rfl

theorem edscr_read_run' (s : State) :
    EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl

theorem crnBits_imp (c : BitVec 4)
    (h : (if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb c 3 3)) == (1#1 : BitVec 1))
      && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb c 1 0)) == (0b11#2 : BitVec 2))
      then true else false) = true) :
    (c == 0b1011#4 || c == 0b1111#4) = true := by
  revert h; revert c; decide

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
