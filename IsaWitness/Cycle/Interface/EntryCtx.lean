/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model.Add3
public import IsaWitness.Arch.Interface.Exception.Entry

@[expose] public noncomputable section

/-! # Cycle.EntryCtx: foundational (statements only). The ordinary exception-entry context that S6
names (`Exception.Iesb.EntryCtx`), verbatim from v10 `Arch.Exception.Internal.EntryIesb`;
carried by Cycle until Arch [F] exports it (SPRINT-90). -/

set_option autoImplicit false

open IsaWitness.ModelIface.Model IsaWitness.Std.Exception
namespace IsaWitness.Std.Exception.Iesb

structure EntryCtx (el : BitVec 2) (s : State) : Prop where
  /-- Sail's own entry assertion: the target exists, is AArch64, and is not below the current level.
  -/
  haveEL : Query (HaveEL el) s true
  targetA64 : QueryD (ELUsingAArch32 el) s false
  notBelow : s.regs.PSTATE.EL.toNat ≤ el.toNat
  el_ne0 : el ≠ 0#2
  /-- Taken from AArch64 state. -/
  fromA64 : s.regs.PSTATE.nRW = 0#1
  /-- Not in Debug state (debug-state entry is a separate function). -/
  notHalted : Query (Halted ()) s false
  /-- No transaction in progress (otherwise the transaction fails first). -/
  noTx : Query (HaveTME ()) s false ∨ s.regs.TSTATE.depth = 0
  /-- The security state of the target level is well defined (the model raises `Unreachable` on
reserved SCR_EL3.{NSE, NS}). -/
  secState : ∃ ss, QueryD (SecurityStateAtEL el) s ss

end IsaWitness.Std.Exception.Iesb
