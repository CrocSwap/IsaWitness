/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptMain

public section
/-! [X] (surge E1'): exports `S3Interrupt.takePending_hcr_of_route`. Under the routing half of
QuietPend (`TGE = 1 ∨ AMO = IMO = FMO = 0`), a taken interrupt poll from an EL0 user state leaves
HCR_EL2 unchanged. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3InterruptRoute
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

theorem takePending_hcr_of_route
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    (s : IsaWitness.Std.State) (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (hroute : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1))
    {t : IsaWitness.Std.State}
    (hr : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs :=
  IsaWitness.ModelIface.Arch.S3Interrupt.takePending_hcr_of_route s req user0 off0 entryConfig
    noNmi noTme hEdscr hroute hr

/-- Export of `S3Interrupt.takePending_irq_of_route`: under the routing half of QuietPend, a taken
poll from an EL0 user state is a physical IRQ at vector offset `0x80`, not targeting EL3 when
`SCR_EL3.IRQ = 0`. -/
theorem takePending_irq_of_route
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    (s : IsaWitness.Std.State) (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (hroute : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1))
    {t : IsaWitness.Std.State}
    (hr : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord), rec.exceptype = .Exception_IRQ ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧ t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC 0x80 s t ∧
      (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 → el ≠ 3#2) :=
  IsaWitness.ModelIface.Arch.S3Interrupt.takePending_irq_of_route s req user0 off0 entryConfig
    noNmi noTme hEdscr hroute hr

end IsaWitness.Export.S3InterruptRoute
