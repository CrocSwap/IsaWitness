/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Core.SuccessFrame.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Kit.Core.SuccessFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
abbrev State := SequentialState Regs oracleChoiceSource

def Preserves {ε σ α π : Type} (project : σ → π) (action : EStateM ε σ α) : Prop :=
  ∀ before value after, action before = .ok value after → project after = project before

def NeverReturns {ε σ α : Type} (action : EStateM ε σ α) : Prop :=
  ∀ before value after, action before ≠ .ok value after

/-- Excluding an inner Except error is essential before using a nonreturning
continuation: an early return would otherwise bypass that continuation. -/
def NoEarlyError {ε ε' σ α : Type} (action : ExceptT ε' (EStateM ε σ) α) : Prop :=
  ∀ before error after, action before ≠ .ok (.error error) after

end IsaWitness.Std.Kit.Core.SuccessFrame
