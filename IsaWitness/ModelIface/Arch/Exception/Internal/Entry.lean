/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Exception entry (statements, v0)

`AArch64_TakeException el rec ret off`, the model's single AArch64 exception-entry function, stated
as a
receipt: the run ends in the architectural outcome `Error_ExceptionTaken`, and the final state is
given
exactly. Each register written, with its value, is either a function of the pre-state or the result
of a
model query named in `EntryQ` (tied to the model by `EntryQ.Reads`). Everything outside
`entryFootprint el`
is unchanged. Memory and tags are unchanged.

Model draws are named in `EntryDraws` and never dropped. `zeroBtype` decides SPSR.BTYPE for
exception types
outside the model's zeroing list; `farUnknown` is the UNKNOWN FAR value written for non-abort
exceptions;
`hpfarUnknown` is the UNKNOWN HPFAR.FIPA value written on entry to EL2 without a valid IPA.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-! ## Banked registers per target exception level -/

omit hMF in
def vbarOf : BitVec 2 → Bank_BitVec_64
  | 1 => .VBAR_EL1 | 2 => .VBAR_EL2 | _ => .VBAR_EL3

/-! ## Context: Sail predicates under which entry is the ordinary (non-debug, non-transactional)
  path -/


/-! ## Query results the receipt is stated in -/

/-! ## Entry-time model conditions (model text, verbatim sub-expressions of `AArch64_TakeException`)
  -/

omit hMF in
/-- **E1 (statement).** The exception-entry receipt. -/
def TakeExceptionReceipt (sub : SubFootprints) : Prop :=
  ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    EntryCtx el s → CatchQuiet s →
    ∃ (q : EntryQ) (d : EntryDraws) (t : State),
      q.Reads el rec off s ∧
      AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧
      t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
      t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
        N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
      t.regs._PC = q.pc ∧
      (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
      (reports rec = true → t.regs.bank_BitVec_64 (farOf el) =
        if reportsFar rec.exceptype then rec.vaddress else d.farUnknown) ∧
      (reports rec = false → t.regs.bank_BitVec_64 (esrOf el) = s.regs.bank_BitVec_64 (esrOf el) ∧
        t.regs.bank_BitVec_64 (farOf el) = s.regs.bank_BitVec_64 (farOf el)) ∧
      (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags


omit hMF in
/-- **T1 (statement).** The BTYPE draw is oblivious when PSTATE.BTYPE is already zero. -/
def ZeroBtypeOblivious : Prop :=
  ∀ (q : EntryQ) (rec : ExceptionRecord) (d d' : EntryDraws), q.psr.extractLsb' 10 2 = 0#2 →
    d.farUnknown = d'.farUnknown → d.hpfarUnknown = d'.hpfarUnknown → entrySpsr q rec d = entrySpsr
        q rec d'

omit hMF in
/-- **E1b (statement).** The saved SPSR carries the pre-entry NZCV in bits 31:28 (what the user
projection reads
at the entered state), whatever the BTYPE draw and NV adjustment. -/
def EntrySpsrNzcv : Prop :=
  ∀ (s : State) (psr : BitVec 64) (q : EntryQ) (rec : ExceptionRecord) (d : EntryDraws),
    s.regs.PSTATE.nRW = 0#1 → Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr → q.psr = psr
        →
    (entrySpsr q rec d).extractLsb' 31 1 = s.regs.PSTATE.N ∧ (entrySpsr q rec d).extractLsb' 30 1 =
        s.regs.PSTATE.Z ∧
    (entrySpsr q rec d).extractLsb' 29 1 = s.regs.PSTATE.C ∧ (entrySpsr q rec d).extractLsb' 28 1 =
        s.regs.PSTATE.V

end IsaWitness.Std.Exception
