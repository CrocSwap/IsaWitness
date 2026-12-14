/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Cycle.Interface.S3.Calls
@[expose] public section
/-!
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport

[F], D903: additive ArchFacts export for `Arch.Fetch.Internal.Receipt.Transport`
and `AArch64_TakeException` EDSCR preservation.
-/

namespace IsaWitness.Std.Exception.Iesb
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView.LocAlg
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false in
/-- Facts restated from `Arch.Fetch.Internal.Receipt.Transport` and `EntryIesbSuffix`. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  receipt_transport_nil : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
      (off : Int) (hel : el = 1#2 ∨ el = 2#2) (s e t : State)
      (ha64 : s.regs.PSTATE.nRW = 0#1)
      (hregs : e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
      (h : Receipt entrySub el rec ret off e t),
      Receipt { entrySub with spe := entrySub.spe ++ [] } el rec ret off s t
  receipt_transport_see_mem : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
      (off : Int) (hel : el = 1#2 ∨ el = 2#2) (s e t : State)
      (ha64 : s.regs.PSTATE.nRW = 0#1)
      (hregs : Footprint.restore [.bInt .SEE] s.regs e.regs = s.regs)
      (htags : e.tags = s.tags)
      (h : Receipt entrySub el rec ret off e t),
      ∃ (q : EntryQ) (d : EntryDraws),
        q.Reads el rec off s ∧
        t.regs.bank_BitVec_64 (elrOf el) = ret ∧
        t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
        t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
          N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z,
          C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
        t.regs._PC = q.pc ∧
        (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
        (entryFootprint el
          (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bInt .SEE]))).restore
          s.regs t.regs = s.regs ∧
        t.mem = e.mem ∧ t.tags = s.tags
  takeException_preserves_edscr : ∀ (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
      (rec : ExceptionRecord)
      (hkind : rec.exceptype = .Exception_Uncategorized ∨
        rec.exceptype = .Exception_BranchTarget ∨ rec.exceptype = .Exception_DataAbort)
      (ret : BitVec 64)
      (off : Int) (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
      (hrun : AArch64_TakeException el rec ret off s =
        .error (.User (.Error_ExceptionTaken ())) t),
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs
  reads_transport_agree : ∀ (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
      (hel : el ≠ 0#2) (s e : State) (ha64 : s.regs.PSTATE.nRW = 0#1)
      (hview : Agree entryReadLocs s.regs e.regs) (h : q.Reads el rec off e),
      q.Reads el rec off s
  s6_exceptionEntry_far : ∀ (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
      (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
      (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : ArmFull.exception) (t : State)
      (hrun : AArch64_TakeException el rec ret off s = .error (.User e) t),
      (reports rec = true → reportsFar rec.exceptype = true →
        t.regs.bank_BitVec_64 (farOf el) = rec.vaddress) ∧
      (reports rec = false →
        t.regs.bank_BitVec_64 (farOf el) = s.regs.bank_BitVec_64 (farOf el))
end IsaWitness.Std.Exception.Iesb
