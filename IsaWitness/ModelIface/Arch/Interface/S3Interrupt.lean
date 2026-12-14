/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Debug

/-!
# [F] S3 Interrupt transport facts (D971)

Pure-Arch interface for `PartInterrupt`: the 6-arm transported
`TakePendingInterrupts` outcome and `Iesb.Reads` transport across `Drive.Same`.
-/

set_option autoImplicit false

namespace IsaWitness.ModelIface.Arch.S3Interrupt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

public section

class Facts : Prop where
  takePendingInterrupts_transported_arch :
    ∀ (s : IsaWitness.Std.State) (req : InterruptReq)
      (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
      (entryConfig : EntryLivenessConfig s.regs)
      (noNmi : featureAt s.regs .FEAT_NMI = false)
      (noTme : featureAt s.regs .FEAT_TME = false)
      (ras : featureAt s.regs .FEAT_RAS = true)
      (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈
        ([1#6, 2#6] : List (BitVec 6))),
      (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
      (∃ (t : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
        (rec.exceptype = .Exception_IRQ ∨ rec.exceptype = .Exception_FIQ ∨
          rec.exceptype = .Exception_SError) ∧
        (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
        t.regs.PSTATE.EL = el ∧
        Iesb.Receipt
          { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
          el rec s.regs._PC off s t ∧
        Exception.reportsFar rec.exceptype = false ∧
        (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
  reads_transport_same :
    ∀ (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
      (hel : el ≠ 0#2) (s0 s : IsaWitness.Std.State)
      (haa : s.regs.PSTATE.nRW = 0#1) (hregs : s0.regs = s.regs)
      (hq : q.Reads el rec off s0),
      q.Reads el rec off s

end

end IsaWitness.ModelIface.Arch.S3Interrupt
