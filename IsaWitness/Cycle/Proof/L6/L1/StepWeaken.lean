/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.RunOK

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof.S3V2
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Strong-to-strong step property (`Ps`, M12 StepHelpers). -/
def Ps (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- Weak-to-weak step property (`Pw`). -/
def Pw (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s → RunOK (ExecW sX) (ExcTakenDone W sX) (m s)

variable {W : Footprint} {sX : State}

theorem ps_iff {α : Type} {m : SailM α} : Ps W sX m ↔
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl

theorem pt_iff {α : Type} {m : SailM α} : Pt W sX m ↔
    ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl

theorem pw_iff {α : Type} {m : SailM α} : Pw W sX m ↔
    ∀ s, ExecW sX s → RunOK (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl

theorem execW_of_execInvW {s : State} (h : ExecInvW W sX s) : ExecW sX s := h.1.1

theorem runOK2_weaken {α : Type} {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s)
    (r : EStateM.Result (Sail.Error exception) State α) (h : RunOK2 Is Iw E r) :
    RunOK2 Iw Iw E r := by
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact hSW t h
  · cases e <;> exact h

theorem pt_of_ps {α : Type} {m : SailM α} (h : Ps W sX m) : Pt W sX m :=
  fun s hs => runOK2_weaken (fun _ => execW_of_execInvW) _ (h s hs)

theorem ps_pure {α : Type} (a : α) : Ps W sX (pure a : SailM α) := fun _ hs => hs
theorem pt_pure {α : Type} (a : α) : Pt W sX (pure a : SailM α) := fun _ hs => execW_of_execInvW hs
theorem pw_pure {α : Type} (a : α) : Pw W sX (pure a : SailM α) := fun _ hs => hs

theorem ps_readReg {α : Type} (r : RegisterRef Regs α) : Ps W sX (readReg r : SailM α) :=
  fun _ hs => hs

theorem pt_readReg {α : Type} (r : RegisterRef Regs α) : Pt W sX (readReg r : SailM α) :=
  fun _ hs => execW_of_execInvW hs

theorem pw_readReg {α : Type} (r : RegisterRef Regs α) : Pw W sX (readReg r : SailM α) :=
  fun _ hs => hs

theorem ps_bind_ps {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : Ps W sX x) (hk : ∀ a, Ps W sX (k a)) : Ps W sX (x >>= k) :=
  fun s hs => runOK2_bind (hx s hs) fun a t _ ht => hk a t ht

theorem ps_bind_pt {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : Ps W sX x) (hk : ∀ a, Pt W sX (k a)) : Pt W sX (x >>= k) :=
  fun s hs => runOK2_bind (hx s hs) fun a t _ ht => hk a t ht

theorem pt_bind_pw {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : Pt W sX x) (hk : ∀ a, Pw W sX (k a)) : Pt W sX (x >>= k) :=
  fun s hs => runOK2_bind (hx s hs) fun a t _ ht => (runOK2_self _).2 (hk a t ht)

theorem pw_bind_pw {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : Pw W sX x) (hk : ∀ a, Pw W sX (k a)) : Pw W sX (x >>= k) :=
  fun s hs => runOK_bind (hx s hs) fun a t _ ht => hk a t ht

theorem ps_ite {α : Type} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → Ps W sX t) (he : ¬ c → Ps W sX e) : Ps W sX (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact he hc

theorem pt_ite {α : Type} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → Pt W sX t) (he : ¬ c → Pt W sX e) : Pt W sX (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact he hc

theorem pw_ite {α : Type} (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → Pw W sX t) (he : ¬ c → Pw W sX e) : Pw W sX (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact he hc

end IsaWitness.Std.Cycle.Proof
