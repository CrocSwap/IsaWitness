/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Internal.Entry` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- The ordinary-entry context. Every clause is a model query result. -/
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
  /-- No implicit error synchronization barrier at entry (otherwise a pending SError may be taken
    first). -/
  noIesb : Query (HaveIESB ()) s false ∨
    ∃ v, QueryD (SCTLR_read el) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧ Query (HaveDoubleFaultExt ()) s
        false
  /-- The security state of the target level is well defined (the model raises `Unreachable` on
  reserved
  SCR_EL3.{NSE, NS}). The catch-check premise is `CatchQuiet`, stated over the entered states. -/
  secState : ∃ ss, QueryD (SecurityStateAtEL el) s ss

/-- **E1-obs (statement, v2 shape).** The receipt of an OBSERVED entry: whenever a run of
`AArch64_TakeException`
from a state in the ordinary-entry context ends in an architectural exception, that exception is
`Error_ExceptionTaken` and the final state is the receipt. Model-internal errors (assertions) are
not outcomes
(the schema's `NoModelError` is a separate obligation); the run never completes normally
(`EndOfInstruction`). -/
@[expose] def TakeExceptionObserved (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : exception) (t : State), AArch64_TakeException el rec ret off s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧
    ∃ (q : EntryQ) (d : EntryDraws),
      q.Reads el rec off s ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧
      t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
      t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
        N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
      t.regs._PC = q.pc ∧
      (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
      (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags

end IsaWitness.Std.Exception
