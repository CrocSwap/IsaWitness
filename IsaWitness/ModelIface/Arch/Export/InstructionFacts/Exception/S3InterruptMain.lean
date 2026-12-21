/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_1
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_0
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0606
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptMain

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain
set_option autoImplicit false

theorem takePendingVector81 :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
      [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
      [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
      [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
      [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open] (s : IsaWitness.Std.State)
      (req : ArmFull.InterruptReq),
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Debug.Off s →
          IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NMI) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
                Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RAS) Bool.true →
                  Membership.mem.{0, 0}
                      (List.cons.{0} (BitVec.ofNat (6 : Nat) (1 : Nat))
                        (List.cons.{0} (BitVec.ofNat (6 : Nat) (2 : Nat)) List.nil.{0}))
                      (BitVec.extractLsb' (0 : Nat) (6 : Nat)
                        (ArmFull.Register._EDSCR.get s.regs)) →
                    Or
                      (Exists.{1}
                        fun
                          (t :
                            Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                        And
                          (Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
                            (EStateM.Result.ok.{0} Bool.false t))
                          (IsaWitness.Std.Exception.Drive.Same s t))
                      (Exists.{1} fun (t : IsaWitness.Std.State) =>
                        Exists.{1} fun (el : BitVec (2 : Nat)) =>
                          Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                            Exists.{1} fun (off : Int) =>
                              And
                                (Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
                                  (EStateM.Result.error.{0}
                                    (Sail.Error.User
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    t))
                                (And
                                  (Or
                                    (And (Eq.{1} rec.exceptype ArmFull.Exception.Exception_IRQ)
                                      (Eq.{1} off (128 : Int)))
                                    (Or
                                      (And (Eq.{1} rec.exceptype ArmFull.Exception.Exception_FIQ)
                                        (Eq.{1} off (256 : Int)))
                                      (And
                                        (Eq.{1} rec.exceptype ArmFull.Exception.Exception_SError)
                                        (Eq.{1} off (384 : Int)))))
                                  (And
                                    (Or (Eq.{1} el (BitVec.ofNat (2 : Nat) (1 : Nat)))
                                      (Or (Eq.{1} el (BitVec.ofNat (2 : Nat) (2 : Nat)))
                                        (Eq.{1} el (BitVec.ofNat (2 : Nat) (3 : Nat)))))
                                    (And (Eq.{1} t.regs.PSTATE.EL el)
                                      (And
                                        (IsaWitness.Std.Exception.Iesb.Receipt
                                          (have __src := IsaWitness.Std.Exception.Iesb.entrySub;
                                          { sve := __src.sve, brbe := __src.brbe,
                                            spe :=
                                              HAppend.hAppend.{0, 0, 0}
                                                IsaWitness.Std.Exception.Iesb.entrySub.spe
                                                (List.cons.{0}
                                                  (IsaWitness.Std.Loc.bBitVec_64
                                                    ArmFull.Bank_BitVec_64.HCR_EL2)
                                                  List.nil.{0}) })
                                          el rec s.regs._PC off s t)
                                        (And
                                          (Eq.{1}
                                            (IsaWitness.Std.Exception.reportsFar rec.exceptype)
                                            Bool.false)
                                          (Membership.mem.{0, 0}
                                            (List.cons.{0} (BitVec.ofNat (6 : Nat) (1 : Nat))
                                              (List.cons.{0} (BitVec.ofNat (6 : Nat) (2 : Nat))
                                                List.nil.{0}))
                                            (BitVec.extractLsb' (0 : Nat) (6 : Nat)
                                              (ArmFull.Register._EDSCR.get t.regs))))))))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Interrupt.takePendingVector81

theorem takePending_cut :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
      [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
      [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
      [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
      [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open] {s t : IsaWitness.Std.State}
      {req : ArmFull.InterruptReq} {ex : ArmFull.exception},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Debug.Off s →
          IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NMI) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
                Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RAS) Bool.true →
                  Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
                      (EStateM.Result.error.{0} (Sail.Error.User ex) t) →
                    Exists.{1} fun (entry : IsaWitness.Std.State) =>
                      Exists.{1} fun (el : BitVec (2 : Nat)) =>
                        Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                          Exists.{1} fun (off : Int) =>
                            And (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                              (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                (And
                                  (Eq.{1}
                                    (ArmFull.Functions.AArch64_TakeException el rec s.regs._PC off
                                      entry)
                                    (EStateM.Result.error.{0} (Sail.Error.User ex) t))
                                  (And (Eq.{1} entry.regs._Z s.regs._Z)
                                    (Eq.{1} entry.events s.events)))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Interrupt.takePending_cut

theorem takePending_frame :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
      [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
      [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
      [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
      [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open] {s t : IsaWitness.Std.State}
      {req : ArmFull.InterruptReq} {ex : ArmFull.exception},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Debug.Off s →
          IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NMI) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
                Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RAS) Bool.true →
                  Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
                      (EStateM.Result.error.{0} (Sail.Error.User ex) t) →
                    Exists.{1} fun (entry : IsaWitness.Std.State) =>
                      Exists.{1} fun (el : BitVec (2 : Nat)) =>
                        Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                          Exists.{1} fun (off : Int) =>
                            And (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                              (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                (And
                                  (Eq.{1}
                                    (ArmFull.Functions.AArch64_TakeException el rec s.regs._PC off
                                      entry)
                                    (EStateM.Result.error.{0} (Sail.Error.User ex) t))
                                  (And
                                    (Or (Eq.{1} entry.regs s.regs)
                                      (Exists.{1} fun (hcr : BitVec (64 : Nat)) =>
                                        Eq.{1} entry.regs
                                          (ArmFull.Register.HCR_EL2.set hcr s.regs)))
                                    (Eq.{1} entry.events s.events)))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Interrupt.takePending_frame

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain
