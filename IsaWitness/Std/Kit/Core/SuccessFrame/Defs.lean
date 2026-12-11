/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Generic preservation for successful state-monad returns, and explicit
-- impossibility of successful return. Error states are never silently framed.
public import IsaWitness.Std.Kit.Core.SourceLoopFrames

@[expose] public section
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
