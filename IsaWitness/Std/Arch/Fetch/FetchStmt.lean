/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Fetch.V22
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt

@[expose] public section

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The access descriptor returned by the model's instruction fetch constructor. -/
noncomputable def ifetchAcc (s : State) : Option AccessDescriptor :=
  runVal (CreateAccDescIFetch ()) s

/-- An aligned, legal EL0 A64 fetch in the scope of the translation equivalence.
The software-step control is the SS field used by `Debug.Off.mdscr`. -/
structure FetchScope (s : State) : Prop where
  ready : FetchReady s
  softwareStepOff : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
  scope : ∃ (acc : AccessDescriptor) (c : Cfg),
    ifetchAcc s = some acc ∧ InScope s s.regs._PC acc c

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
