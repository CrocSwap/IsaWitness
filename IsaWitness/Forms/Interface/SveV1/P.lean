/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.P

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

abbrev Program.Every {k : DeltaKey} (p : Program k) (pred : Prog → Prop) : Prop :=
  ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields), pred (c.prog real x)

/-- Obligations common to register and memory forms. Call policy is supplied separately. -/
structure ProgramFacts {k : DeltaKey} (p : Program k) : Prop where
  mask : ∀ x, p.encode x &&& k.desc.mask = k.desc.value
  inj : Function.Injective p.encode
  onto : ∀ w : BitVec 32, w &&& k.desc.mask = k.desc.value → ∃ x, p.encode x = w
  sat : ∀ c ∈ p.cases, ∃ s, Ready k s ∧ c.ctx.Holds s.regs
  covers : ∀ s, Ready k s → ∃ c ∈ p.cases, c.ctx.Holds s.regs
  reads : p.Every (·.Reads p.reads)
  writes : p.Every (·.Writes p.writes)
  calls : p.Every (·.Calls p.calls)
  choices : p.Every (·.ChoiceSites p.choices)
  raises : p.raises = false → p.Every (·.NoRaise)
  kinds : p.Every (·.Raises p.raiseKinds)
  invisible : ∀ i ∈ p.invisible, i ∈ p.choices
  draws : p.Every (·.DrawsSafe)
  step : Step p

abbrev Inventory := (k : DeltaKey) → Program k

structure RegFacts (inv : Inventory) : Prop where
  cntb : ProgramFacts (inv .cntb)
  dup : ProgramFacts (inv .dup)
  ptrue : ProgramFacts (inv .ptrue)
  whilelo : ProgramFacts (inv .whilelo)

end IsaWitness.Std.SveV1
