/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_0
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0036
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M1197
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Exception.S6FramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Fetch.S3FetchDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4ExcFramesDefs
public import IsaWitness.ModelIface.Arch.Fetch.S4FramesDefs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3Fetch

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S3Fetch
set_option autoImplicit false

theorem fetchAlign_entry_cut :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        Eq.{1} (IsaWitness.Std.haltedAt s.regs) Bool.false →
          Eq.{1} (ArmFull.Functions._get_MDSCR_EL1_Type_SS (ArmFull.Register.MDSCR_EL1.get s.regs))
              (BitVec.ofNat (1 : Nat) (0 : Nat)) →
            Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
              IsaWitness.Std.Exception.CatchQuiet s →
                Ne.{1} (HMod.hMod.{0, 0, 0} s.regs._PC.toNat (4 : Nat)) (0 : Nat) →
                  IsaWitness.Std.UserView.CycleSynchronousEntryConfig s.regs →
                    IsaWitness.Std.UserView.NonSecureCycle s.regs →
                      Eq.{1} (ArmFull.Register.ShouldAdvanceIT.get s.regs) Bool.false →
                        Exists.{1} fun (tE : IsaWitness.Std.State) =>
                          And
                            (Eq.{1} (ArmFull.Functions.__FetchInstr s.regs._PC s)
                              (EStateM.Result.error.{0}
                                (Sail.Error.User
                                  (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                tE))
                            (And
                              (IsaWitness.Std.Cycle.ExceptionOutcomeFrom
                                IsaWitness.Std.Cycle.fetchEntryFp
                                IsaWitness.Std.Cycle.ExceptionClass.alignment s tE)
                              (And (IsaWitness.ModelIface.Arch.S3Fetch.FetchEntryPost s tE)
                                (Exists.{1} fun (entry : IsaWitness.Std.State) =>
                                  Exists.{1} fun (el : BitVec (2 : Nat)) =>
                                    Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                                      And
                                        (Eq.{1}
                                          (IsaWitness.Std.Cycle.fetchEntryFp.restore s.regs
                                            entry.regs)
                                          s.regs)
                                        (And (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                                          (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                            (Eq.{1}
                                              (ArmFull.Functions.AArch64_TakeException el rec
                                                s.regs._PC (0 : Int) entry)
                                              (EStateM.Result.error.{0}
                                                (Sail.Error.User
                                                  (ArmFull.exception.Error_ExceptionTaken
                                                    Unit.unit))
                                                tE))))))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Fetch.fetchAlign_entry_cut

theorem fetchFault_entry_cut :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        Eq.{1} (IsaWitness.Std.haltedAt s.regs) Bool.false →
          Eq.{1} (ArmFull.Functions._get_MDSCR_EL1_Type_SS (ArmFull.Register.MDSCR_EL1.get s.regs))
              (BitVec.ofNat (1 : Nat) (0 : Nat)) →
            Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
              IsaWitness.Std.Exception.CatchQuiet s →
                IsaWitness.Std.UserView.FetchScopeNS s →
                  ∀ (c : IsaWitness.Std.Translate.Cfg),
                    Eq.{1} (IsaWitness.Std.Translate.cfgAt s s.regs._PC) (Option.some.{0} c) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          Membership.mem.{0, 0}
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  IsaWitness.Std.UserView.fetchAccess s.regs._PC).alts
                              alt →
                            Exists.{1} fun (kind : IsaWitness.Std.Translate.FaultKind) =>
                              Exists.{1} fun (level : Nat) =>
                                Eq.{1} alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.fault kind level)) →
                        (∀ (alt : IsaWitness.Std.Translate.Alt),
                            Membership.mem.{0, 0}
                                (IsaWitness.Std.Translate.translate c
                                    (IsaWitness.Std.Translate.memOf s)
                                    IsaWitness.Std.UserView.fetchAccess s.regs._PC).alts
                                alt →
                              ∀ (k : IsaWitness.Std.Translate.FaultKind) (l : Nat),
                                Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.fault k l) →
                                  Eq.{1} alt.update Option.none.{0}) →
                          IsaWitness.Std.UserView.CycleSynchronousEntryConfig s.regs →
                            IsaWitness.Std.UserView.NonSecureCycle s.regs →
                              Eq.{1} (ArmFull.Register.ShouldAdvanceIT.get s.regs) Bool.false →
                                Exists.{1} fun (tE : IsaWitness.Std.State) =>
                                  And
                                    (Eq.{1} (ArmFull.Functions.__FetchInstr s.regs._PC s)
                                      (EStateM.Result.error.{0}
                                        (Sail.Error.User
                                          (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                        tE))
                                    (And
                                      (IsaWitness.Std.Cycle.ExceptionOutcomeFrom
                                        IsaWitness.Std.Cycle.fetchEntryFp
                                        IsaWitness.Std.Cycle.ExceptionClass.instrAbort s tE)
                                      (And (IsaWitness.ModelIface.Arch.S3Fetch.FetchEntryPost s tE)
                                        (Exists.{1} fun (entry : IsaWitness.Std.State) =>
                                          Exists.{1} fun (el : BitVec (2 : Nat)) =>
                                            Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                                              And
                                                (Eq.{1}
                                                  (IsaWitness.Std.Cycle.fetchEntryFp.restore s.regs
                                                    entry.regs)
                                                  s.regs)
                                                (And
                                                  (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                                                  (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                                    (Eq.{1}
                                                      (ArmFull.Functions.AArch64_TakeException el
                                                        rec s.regs._PC (0 : Int) entry)
                                                      (EStateM.Result.error.{0}
                                                        (Sail.Error.User
                                                          (ArmFull.exception.Error_ExceptionTaken
                                                            Unit.unit))
                                                        tE))))))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Fetch.fetchFault_entry_cut

theorem fetchFault_entry_cut_lvl :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
      [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
      [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        Eq.{1} (IsaWitness.Std.haltedAt s.regs) Bool.false →
          Eq.{1} (ArmFull.Functions._get_MDSCR_EL1_Type_SS (ArmFull.Register.MDSCR_EL1.get s.regs))
              (BitVec.ofNat (1 : Nat) (0 : Nat)) →
            Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
              IsaWitness.Std.Exception.CatchQuiet s →
                IsaWitness.Std.UserView.FetchScopeNS s →
                  ∀ (c : IsaWitness.Std.Translate.Cfg),
                    Eq.{1} (IsaWitness.Std.Translate.cfgAt s s.regs._PC) (Option.some.{0} c) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          Membership.mem.{0, 0}
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  IsaWitness.Std.UserView.fetchAccess s.regs._PC).alts
                              alt →
                            Exists.{1} fun (kind : IsaWitness.Std.Translate.FaultKind) =>
                              Exists.{1} fun (level : Nat) =>
                                Eq.{1} alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.fault kind level)) →
                        (∀ (alt : IsaWitness.Std.Translate.Alt),
                            Membership.mem.{0, 0}
                                (IsaWitness.Std.Translate.translate c
                                    (IsaWitness.Std.Translate.memOf s)
                                    IsaWitness.Std.UserView.fetchAccess s.regs._PC).alts
                                alt →
                              ∀ (k : IsaWitness.Std.Translate.FaultKind) (l : Nat),
                                Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.fault k l) →
                                  Eq.{1} alt.update Option.none.{0}) →
                          IsaWitness.Std.UserView.CycleSynchronousEntryConfig s.regs →
                            IsaWitness.Std.UserView.NonSecureCycle s.regs →
                              Eq.{1} (ArmFull.Register.ShouldAdvanceIT.get s.regs) Bool.false →
                                Exists.{1} fun (tE : IsaWitness.Std.State) =>
                                  And
                                    (Eq.{1} (ArmFull.Functions.__FetchInstr s.regs._PC s)
                                      (EStateM.Result.error.{0}
                                        (Sail.Error.User
                                          (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                        tE))
                                    (And
                                      (IsaWitness.Std.Cycle.ExceptionOutcomeFrom
                                        IsaWitness.Std.Cycle.fetchEntryFp
                                        IsaWitness.Std.Cycle.ExceptionClass.instrAbort s tE)
                                      (And (IsaWitness.ModelIface.Arch.S3Fetch.FetchEntryPost s tE)
                                        (Exists.{1} fun (entry : IsaWitness.Std.State) =>
                                          Exists.{1} fun (el : BitVec (2 : Nat)) =>
                                            Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                                              And
                                                (Eq.{1}
                                                  (IsaWitness.Std.Cycle.fetchEntryFp.restore s.regs
                                                    entry.regs)
                                                  s.regs)
                                                (And
                                                  (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                                                  (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                                    (And
                                                      (Eq.{1}
                                                        (ArmFull.Functions.AArch64_TakeException el
                                                          rec s.regs._PC (0 : Int) entry)
                                                        (EStateM.Result.error.{0}
                                                          (Sail.Error.User
                                                            (ArmFull.exception.Error_ExceptionTaken
                                                              Unit.unit))
                                                          tE))
                                                      (And
                                                        (Or
                                                          (Eq.{1} el
                                                            (BitVec.ofNat (2 : Nat) (1 : Nat)))
                                                          (Eq.{1} el
                                                            (BitVec.ofNat (2 : Nat) (2 : Nat))))
                                                        (Eq.{1} el
                                                          (IsaWitness.Std.Exception.abortTarget
                                                            (Prod.fst.{0, 0}
                                                              (IsaWitness.Std.Regime.el2Enabled
                                                                entry))
                                                            ((ArmFull.Register.HCR_EL2.get
                                                                  entry.regs).getLsbD
                                                              (27 : Nat))
                                                            Bool.false))))))))) :=
  @_root_.IsaWitness.ModelIface.Arch.S3Fetch.fetchFault_entry_cut_lvl

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S3Fetch
