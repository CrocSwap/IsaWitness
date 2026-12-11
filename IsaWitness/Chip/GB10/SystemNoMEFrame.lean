/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A source action has no model error and preserves registers whenever it returns normally. -/
def FramedNoME {α : Type} (base : State) (a : SailM α) : Prop :=
  ∀ s, s.regs = base.regs → NoME a s ∧ ∀ v t, a s = .ok v t → t.regs = s.regs

namespace FramedNoME

theorem bind {α β : Type} (base : State) (a : SailM α) (k : α → SailM β)
    (first : FramedNoME base a) (next : ∀ v, FramedNoME base (k v)) :
    FramedNoME base (EStateM.bind a k) := by
  intro s same
  obtain ⟨safe, frame⟩ := first s same
  refine ⟨noME_bind safe (fun v t h => (next v t ((frame v t h).trans same)).1), ?_⟩
  intro w u result
  cases ran : a s with
  | ok v t =>
    have kept := frame v t ran
    have final : k v t = .ok w u := by simpa only [EStateM.bind, ran] using result
    exact ((next v t (kept.trans same)).2 w u final).trans kept
  | error err t => simp only [EStateM.bind, ran] at result; cases result

theorem branch {α : Type} {base : State} {p : Prop} [Decidable p] {a b : SailM α}
    (yes : FramedNoME base a) (no : FramedNoME base b) : FramedNoME base (if p then a else b) := by
  split <;> assumption

theorem query {α : Type} (base : State) (a : SailM α)
    (runs : ∀ s, ∃ v t, a s = .ok v t ∧ t.regs = s.regs) : FramedNoME base a := by
  intro s _
  obtain ⟨v, t, ran, kept⟩ := runs s
  refine ⟨noME_of_ok ran, ?_⟩
  intro w u result
  rw [ran] at result
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj result
  exact kept

theorem userError {α : Type} {base : State} {a : SailM α}
    (runs : ∀ s, s.regs = base.regs → ∃ e t, a s = .error (.User e) t) : FramedNoME base a := by
  intro s same
  obtain ⟨e, t, ran⟩ := runs s same
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro err u result
    rw [ran] at result
    cases result
    exact ⟨e, rfl⟩
  · intro v u result
    rw [ran] at result
    cases result

theorem systemTrap (base : State) (target : BitVec 2) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base)
    (level : target = EL1 ∨ target = EL2 ∨ target = EL3) :
    FramedNoME base (AArch64_SystemAccessTrap target 24) := by
  apply userError
  intro s same
  have phaseS := Decode.cycleExecReady_sameRegs same phase
  have enabled : el2At base.regs = true := by
    have host := vheHostAt shape
    simp only [hostAt, Bool.and_eq_true] at host
    exact host.1.2
  obtain ⟨t, took, _⟩ := systemTrapClasses_ready target 24 s phaseS (same.symm ▸ latch)
    (same.symm ▸ shape.hardware.full) level (fun _ => by
      rw [el2Enabled_at_user s ((cycleExecReady_iff s).1 phaseS).1.user, same]
      exact enabled) (Or.inr (Or.inr rfl))
  exact ⟨_, t, took⟩

end FramedNoME
end IsaWitness.Chip.GB10
end
