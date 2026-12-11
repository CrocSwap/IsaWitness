/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkReadiness
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option Elab.async false

def Steady {α : Type} (s : State) (a : SailM α) (post : α → Prop) : Prop :=
  walkSnapshot (stateOf (a s)) = walkSnapshot s ∧
    match a s with
    | .ok v _ => post v
    | .error (.User _) _ => False
    | .error _ _ => True

theorem steadyOfReads {α : Type} {s : State} {a : SailM α} {p : α → Prop}
    (read : CacheQuery.Reads s p a) : Steady s a p := by
  obtain ⟨reg, val⟩ := read s rfl
  exact ⟨congrArg (Footprint.restore walkWrites default) reg, val⟩

theorem steadyPure {α : Type} {s : State} {p : α → Prop} (v : α) (hv : p v) :
    Steady s (pure v : SailM α) p := ⟨rfl, hv⟩

theorem steadyBind {α β : Type} {s : State} {a : SailM α} {k : α → SailM β} {p : α → Prop} {q : β → Prop}
    (first : Steady s a p) (rest : ∀ v t, walkSnapshot t = walkSnapshot s → p v → Steady t (k v) q) :
    Steady s (EStateM.bind a k) q := by
  obtain ⟨same, prop⟩ := first
  cases h : a s with
  | ok v t =>
    simp only [h, stateOf] at same prop
    obtain ⟨fr, val⟩ := rest v t same prop
    simpa only [Steady, EStateM.bind, h] using And.intro (fr.trans same) val
  | error e t =>
    cases e <;> simpa only [Steady, EStateM.bind, h, stateOf] using And.intro same prop

theorem steadyRun {α : Type} {s t : State} {v : α} {a : SailM α} {p : α → Prop}
    (eq : a s = .ok v t) (regs : t.regs = s.regs) (prop : p v) : Steady s a p := by
  simp only [Steady, eq, stateOf]
  exact ⟨congrArg (Footprint.restore walkWrites default) regs, prop⟩

theorem steadySpe (s : State) (mask : Bool) (phase : CycleExecReady s) :
    Steady s (do pure ((← readReg Register.SPESampleInFlight) && mask) : SailM Bool) (· = false) := by
  refine ⟨rfl, ?_⟩
  change (Register.SPESampleInFlight.get s.regs && mask) = false
  rw [((cycleExecReady_iff s).1 phase).1.off.speIdle]
  rfl

end IsaWitness.Std.UserView.Decode.CacheWalk
end
