/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptEdscr
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3El3Traps
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private theorem el_ne0_123 (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    el ≠ 0#2 := by
  rcases hel with rfl | rfl | rfl <;> decide

/-- `_EDSCR` preservation across `AArch64_TakeException el` (`el ∈ {1,2,3}`) when
`FEAT_BRBE = false`. -/
theorem takeException_preserves_edscr
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hrun : AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  -- The shared proof also covers enabled BRBE.
  have _ := hNoBrbe
  exact IsaWitness.ModelIface.Arch.S3Interrupt.takeException_preserves_edscr
    el (el_ne0_123 el hel) rec ret off s t hc hq hrun

/-- `_EDSCR` preservation across `AArch64_TakeException 3#2` when `FEAT_BRBE = false`. -/
theorem takeException3_preserves_edscr
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx 3#2 s) (hq : CatchQuiet s)
    (hNoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hrun : AArch64_TakeException 3#2 rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    Register._EDSCR.get t.regs = Register._EDSCR.get s.regs :=
  takeException_preserves_edscr 3#2 (Or.inr (Or.inr rfl)) rec ret off s t hc hq hNoBrbe hrun

end IsaWitness.ModelIface.Arch.S3El3Traps
