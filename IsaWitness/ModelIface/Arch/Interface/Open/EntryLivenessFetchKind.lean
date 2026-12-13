/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch

@[expose] public section
/-!
# EntryLivenessFetchKind (D860/D869)

`AArch64_TakeException` from EL0 is taken for the two fetch-side kinds (PCAlignment, IllegalState),
which `EntryLiveness.Facts.takeException_el0_taken` (`EntryLivenessKind`) leaves out. A new class
(C2f: frozen classes take no new fields). OPEN: the v10 proof uses private v10 Arch internals
(`EntryLiveness`, `EntryReportRuns`); runtime-arch owns its instance. Named on the release card.
-/
set_option autoImplicit false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView

/-- OPEN (D860): EL0 exception entry is taken for the fetch-side exception kinds. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryLivenessFetchKind.Open [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  takeException_el0_taken_fetchKind : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (el0 : s.regs.PSTATE.EL = EL0) (cfg : EntryLivenessConfig s.regs)
    (recKind : rec.exceptype = .Exception_PCAlignment ∨ rec.exceptype = .Exception_IllegalState)
        (recNoPa : rec.pavalid = false),
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t

end IsaWitness.Std.UserView
