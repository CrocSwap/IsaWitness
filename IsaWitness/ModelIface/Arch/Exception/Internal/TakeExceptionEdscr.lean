/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptEdscr
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.TakeExceptionEdscrSeg4
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.TakeExceptionEdscr
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

public theorem takeException_preserves_edscr
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) (rec : ExceptionRecord)
    (hkind : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_BranchTarget ∨
      rec.exceptype = .Exception_DataAbort)
    (ret : BitVec 64) (off : Int) (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hrun : AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  -- The shared proof covers every exception kind.
  have _ := hkind
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  exact IsaWitness.ModelIface.Arch.S3Interrupt.takeException_preserves_edscr
    el hne rec ret off s t hc hq hrun

end IsaWitness.Std.Exception.TakeExceptionEdscr
