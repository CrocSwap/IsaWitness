/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryFps
public import IsaWitness.Std.Arch.Exception.Internal.MzKeep

public section

/-! Ordinary AArch64 exception entry with implicit error synchronization enabled. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false

/-- The ordinary entry context, including configurations that enable IESB and DoubleFault. -/
structure EntryCtx (el : BitVec 2) (s : State) : Prop where
  /-- Sail's own entry assertion: the target exists, is AArch64, and is not below the current level. -/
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
  /-- The security state of the target level is well defined (the model raises `Unreachable` on reserved
  SCR_EL3.{NSE, NS}). -/
  secState : ∃ ss, QueryD (SecurityStateAtEL el) s ss

/-- The SVE, branch-record and SPE footprint components used by the E1 receipt. -/
@[expose] def entrySub : SubFootprints where
  sve := sveFp
  brbe := brbeFp
  spe := speSub
  sve_keeps_v := mz_keeps_v

/-- The register and memory receipt for an observed entry. -/
@[expose] def Receipt (sub : SubFootprints) (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s t : State) : Prop :=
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

/-- An ordinary AArch64 entry never returns normally. Its architectural outcome, when observed,
is exception taken with the register and memory receipt. -/
@[expose] def TakeExceptionObserved (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : exception) (t : State), AArch64_TakeException el rec ret off s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧ Receipt sub el rec ret off s t

end IsaWitness.Std.Exception.Iesb
