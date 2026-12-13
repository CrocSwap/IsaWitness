/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.OrderedCutDefs
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/A46: the V3 data trace of a run and the V3 cuts (definitions only) -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

@[expose] public section

/-- The V3 data bytes of the run from `s` to `t` (V3 also counts SVE data accesses as explicit). -/
def runBytesV3 (s t : State) : List VByte := traceBytes (dataVATraceV3 (eventDelta s t))

/-- No SVE data access event between `s` and `t`. -/
def NoSveData (s t : State) : Prop := ∀ e ∈ eventDelta s t, sveDataEvent e = false

/-- The memory fault cut with the V3 data trace. -/
def MemFaultCutV3 (s t : State) (L : List (Bool × BitVec 64 × Nat)) (n : Nat)
    (Wr : List (BitVec 64 × BitVec 8)) :
    Prop :=
  MemFaultCut s t L n Wr ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ (accBytes L).take n

/-- `OrderedCut` with the V3 data trace. -/
def OrderedCutV3 (s : State) (r : EStateM.Result (Sail.Error exception) State Unit)
    (L : List (Bool × BitVec 64 × Nat)) (ws : List (BitVec 64 × BitVec 8)) : Prop :=
  match r with
  | .ok _ t => MemFaultCutV3 s t L (accBytes L).length ws
  | .error e t => e = .User (.Error_ExceptionTaken ()) ∧
      ∃ n wr, MemFaultCutV3 s t L n wr ∧ n < (accBytes L).length ∧ wr <+: ws

end

end IsaWitness.Std.Leak
