/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false


omit hMF in
/-- The register writes of successful A64 instruction fetch with software step disabled. -/
noncomputable def fetchRegs (s : State) (va : BitVec 64) : Regs :=
  Register.InGuardedPage.set (fetchGuarded s va)
    (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs))

omit hMF in
/-- Where the word view answers, the Sail fetch returns it and performs exactly the
selected translation's leaf update. -/
def FetchProducer : Prop :=
  ∀ (s : State), FetchScope s → ∀ w, fetchWord? s s.regs._PC = some w →
    ∃ (t : State) (c : Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧ t.mem = applyUpdate c.ee s.mem u

omit hMF in
/-- `FetchScope` without `FetchReady.noStep` (`PSTATE.SS = 0`). NEW (SPRINT-90, D819 H2,
cycle-design): the signed S4 has no `PSTATE.SS` premise. With `MDSCR_EL1.SS = 0` software step is
inactive, so `CheckSoftwareStep` never reads `PSTATE.SS`. -/
structure FetchScopeNS (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  legal : s.regs.PSTATE.IL = 0#1
  aligned : s.regs._PC.toNat % 4 = 0
  softwareStepOff : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
  scope : ∃ (acc : AccessDescriptor) (c : Cfg),
    ifetchAcc s = some acc ∧ InScope s s.regs._PC acc c

/-- `FetchProducer` over `FetchScopeNS` (no `PSTATE.SS` premise). NEW (SPRINT-90, D819 H2,
cycle-design). -/
def FetchProducerNS : Prop :=
  ∀ (s : State), FetchScopeNS s → ∀ w, fetchWord? s s.regs._PC = some w →
    ∃ (t : State) (c : Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧ t.mem = applyUpdate c.ee s.mem u

end IsaWitness.Std.UserView
