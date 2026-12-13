/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

@[expose] public noncomputable section
/-! `cutRegs` (from `Arch.Fetch.Internal.S4Frames`), `fetchRegs` and `FetchProducer` (from
`Arch.Fetch.FetchStmt`), same names (D822/D862), for Step's fetch modules. -/

namespace IsaWitness.Std.UserView
open ArmFull ArmFull.Functions Sail
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
def cutRegs (s : State) : Regs :=
  Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)

/-- The register writes of successful A64 instruction fetch with software step disabled. -/
noncomputable def fetchRegs (s : State) (va : BitVec 64) : Regs :=
  Register.InGuardedPage.set (fetchGuarded s va)
    (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs))

/-- Where the word view answers, the Sail fetch returns it and performs exactly the
selected translation's leaf update. -/
def FetchProducer : Prop :=
  ∀ (s : State), FetchScope s → ∀ w, fetchWord? s s.regs._PC = some w →
    ∃ (t : State) (c : Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧ t.mem = applyUpdate c.ee s.mem u
end IsaWitness.Std.UserView
