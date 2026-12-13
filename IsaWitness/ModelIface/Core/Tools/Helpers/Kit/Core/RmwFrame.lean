/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
-- CORE: Read-modify-write of one register through a middle action `m` that keeps the register: if
-- the write keeps `project` on every state (with the value read from that state), the whole block
-- keeps it. All-results and successful-returns versions; used by the projection-frame generator's
-- RMW rule.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull

namespace IsaWitness.Std.Kit.Core
local notation "State" => SequentialState Regs oracleChoiceSource

theorem ObservationFrame.rmw_preserves {γ τ π : Type} (project : State → π) (R : RegisterRef Regs τ)
    (m : SailM γ) (g : τ → γ → τ)
    (hmR : ObservationFrame.Preserves (fun s : State => R.get s.regs) m)
    (hmP : ObservationFrame.Preserves project m)
    (hg : ∀ (s : State) (x : γ),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs) x) : SailM PUnit) s))
          = project s) :
    ObservationFrame.Preserves project
      (PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) : SailM PUnit) := by
  intro s
  have h1 := hmR s
  have h2 := hmP s
  cases hms : m s with
  | ok x t =>
    rw [hms] at h1 h2
    simp only [ObservationFrame.stateOf] at h1 h2
    have := hg t x
    rw [h1] at this
    simp only [bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          hms,
      ObservationFrame.stateOf]
    exact this.trans h2
  | error e t =>
    rw [hms] at h2
    simp only [ObservationFrame.stateOf] at h2
    simp only [bind, EStateM.bind, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
        pure,
      EStateM.pure, hms, ObservationFrame.stateOf]
    exact h2

theorem SuccessFrame.rmw_preserves {γ τ π : Type} (project : State → π) (R : RegisterRef Regs τ)
    (m : SailM γ) (g : τ → γ → τ)
    (hmR : SuccessFrame.Preserves (fun s : State => R.get s.regs) m)
    (hmP : SuccessFrame.Preserves project m)
    (hg : ∀ (s : State) (x : γ),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs) x) : SailM PUnit) s))
          = project s) :
    SuccessFrame.Preserves project
      (PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) : SailM PUnit) := by
  intro s v u h
  cases hms : m s with
  | ok x t =>
    simp only [bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          hms] at h
    cases h
    have e1 := hmR s x t hms
    have e2 := hmP s x t hms
    have := hg t x
    simp only at e1
    rw [e1] at this
    exact this.trans e2
  | error e t =>
    simp only [bind, EStateM.bind, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
        pure,
      EStateM.pure, hms] at h
    cases h


theorem ObservationFrame.rmw0_preserves {τ π : Type} (project : State → π) (R : RegisterRef Regs τ)
    (g : τ → τ)
    (hg : ∀ (s : State),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs)) : SailM PUnit) s)) =
          project s) :
    ObservationFrame.Preserves project
      (PreSail.readReg R >>= fun w => PreSail.writeReg R (g w) : SailM PUnit) := by
  intro s
  simpa only [bind, EStateM.bind, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, ObservationFrame.stateOf] using hg s

theorem ObservationFrame.rmw0_bind_preserves {τ π β : Type} (project : State → π)
    (R : RegisterRef Regs τ)
    (g : τ → τ) (k : PUnit → SailM β)
    (hg : ∀ (s : State),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs)) : SailM PUnit) s)) =
          project s)
    (hk : ∀ u, ObservationFrame.Preserves project (k u)) :
    ObservationFrame.Preserves project
      (PreSail.readReg R >>= fun w => PreSail.writeReg R (g w) >>= k : SailM β) :=
  ObservationFrame.bind_preserves project _ k (ObservationFrame.rmw0_preserves project R g hg) hk

theorem ObservationFrame.rmw_bind_preserves {γ τ π β : Type} (project : State → π)
    (R : RegisterRef Regs τ)
    (m : SailM γ) (g : τ → γ → τ) (k : PUnit → SailM β)
    (hmR : ObservationFrame.Preserves (fun s : State => R.get s.regs) m)
    (hmP : ObservationFrame.Preserves project m)
    (hg : ∀ (s : State) (x : γ),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs) x) : SailM PUnit) s))
          = project s)
    (hk : ∀ u, ObservationFrame.Preserves project (k u)) :
    ObservationFrame.Preserves project
      (PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) >>= k : SailM
                                                       β) := by
  have h : ObservationFrame.Preserves project
      ((PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) : SailM PUnit) >>=
                                                        k) :=
    ObservationFrame.bind_preserves project _ k (ObservationFrame.rmw_preserves project R m g hmR
        hmP hg) hk
  simpa only [bind_assoc] using h

theorem SuccessFrame.rmw0_preserves {τ π : Type} (project : State → π) (R : RegisterRef Regs τ)
    (g : τ → τ)
    (hg : ∀ (s : State),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs)) : SailM PUnit) s)) =
          project s) :
    SuccessFrame.Preserves project
      (PreSail.readReg R >>= fun w => PreSail.writeReg R (g w) : SailM PUnit) :=
  SuccessFrame.from_all project _ (ObservationFrame.rmw0_preserves project R g hg)

theorem SuccessFrame.rmw0_bind_preserves {τ π β : Type} (project : State → π)
    (R : RegisterRef Regs τ)
    (g : τ → τ) (k : PUnit → SailM β)
    (hg : ∀ (s : State),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs)) : SailM PUnit) s)) =
          project s)
    (hk : ∀ u, SuccessFrame.Preserves project (k u)) :
    SuccessFrame.Preserves project
      (PreSail.readReg R >>= fun w => PreSail.writeReg R (g w) >>= k : SailM β) :=
  SuccessFrame.bind_preserves project _ k (SuccessFrame.rmw0_preserves project R g hg) hk

theorem SuccessFrame.rmw_bind_preserves {γ τ π β : Type} (project : State → π)
    (R : RegisterRef Regs τ)
    (m : SailM γ) (g : τ → γ → τ) (k : PUnit → SailM β)
    (hmR : SuccessFrame.Preserves (fun s : State => R.get s.regs) m)
    (hmP : SuccessFrame.Preserves project m)
    (hg : ∀ (s : State) (x : γ),
      project (ObservationFrame.stateOf ((PreSail.writeReg R (g (R.get s.regs) x) : SailM PUnit) s))
          = project s)
    (hk : ∀ u, SuccessFrame.Preserves project (k u)) :
    SuccessFrame.Preserves project
      (PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) >>= k : SailM
                                                       β) := by
  have h : SuccessFrame.Preserves project
      ((PreSail.readReg R >>= fun w => m >>= fun x => PreSail.writeReg R (g w x) : SailM PUnit) >>=
                                                        k) :=
    SuccessFrame.bind_preserves project _ k (SuccessFrame.rmw_preserves project R m g hmR hmP hg) hk
  simpa only [bind_assoc] using h

end IsaWitness.Std.Kit.Core
