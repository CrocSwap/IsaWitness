/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Internal.EntryIesb` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception.Iesb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- The ordinary entry context, including configurations that enable IESB and DoubleFault. -/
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
  reserved
  SCR_EL3.{NSE, NS}). -/
  secState : ∃ ss, QueryD (SecurityStateAtEL el) s ss

/-- An ordinary AArch64 entry never returns normally. Its architectural outcome, when observed,
is exception taken with the register and memory receipt. -/
@[expose] def TakeExceptionObserved (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : exception) (t : State), AArch64_TakeException el rec ret off s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧ Receipt sub el rec ret off s t

end IsaWitness.Std.Exception.Iesb
