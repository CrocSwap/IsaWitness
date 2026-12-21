/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_0
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0036
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0253
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DataAbort
set_option autoImplicit false

theorem dataAbort_take_log :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s before : IsaWitness.Std.State)
      (va : BitVec (64 : Nat)) (fault : ArmFull.FaultRecord),
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NV2) Bool.false →
              Ne.{1} s.regs.__ThisInstrEnc ArmFull.__InstrEnc.__T16 →
                Eq.{1} before.regs s.regs →
                  IsaWitness.Std.Exception.TranslationFaultShape fault →
                    Eq.{1} (BEq.beq.{0} fault.access.acctype ArmFull.AccessType.AccessType_IFETCH)
                        Bool.false →
                      Exists.{1} fun (el : BitVec (2 : Nat)) =>
                        Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                          Exists.{1} fun (entry : IsaWitness.Std.State) =>
                            Exists.{1} fun (tE : IsaWitness.Std.State) =>
                              And
                                (Or (Eq.{1} el (BitVec.ofNat (2 : Nat) (1 : Nat)))
                                  (Eq.{1} el (BitVec.ofNat (2 : Nat) (2 : Nat))))
                                (And (Eq.{1} rec.exceptype ArmFull.Exception.Exception_DataAbort)
                                  (And (Eq.{1} entry.regs s.regs)
                                    (And (Eq.{1} entry.mem before.mem)
                                      (And (Eq.{1} entry.tags before.tags)
                                        (And
                                          (Eq.{1} entry.events
                                            (Array.push.{0} before.events
                                              (Sail.ConcurrencyInterfaceV1.Event.takeException
                                                (Option.some.{0} fault))))
                                          (And (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                                            (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                              (And
                                                (Eq.{1}
                                                  (ArmFull.Functions.AArch64_TakeException el rec
                                                    before.regs._PC (0 : Int) entry)
                                                  (EStateM.Result.error.{0}
                                                    (Sail.Error.User
                                                      (ArmFull.exception.Error_ExceptionTaken
                                                        Unit.unit))
                                                    tE))
                                                (And
                                                  (Eq.{1}
                                                    (ArmFull.Functions.AArch64_Abort va fault
                                                      before)
                                                    (EStateM.Result.error.{0}
                                                      (Sail.Error.User
                                                        (ArmFull.exception.Error_ExceptionTaken
                                                          Unit.unit))
                                                      tE))
                                                  (And (Eq.{1} tE.regs.PSTATE.EL el)
                                                    (And
                                                      (IsaWitness.Std.Exception.Iesb.Receipt
                                                        IsaWitness.Std.Exception.Iesb.entrySub el
                                                        rec before.regs._PC (0 : Int) entry tE)
                                                      (And
                                                        (Eq.{1}
                                                          (ArmFull.Register.ShouldAdvanceIT.get
                                                            tE.regs)
                                                          (ArmFull.Register.ShouldAdvanceIT.get
                                                            s.regs))
                                                        (And
                                                          (Eq.{1} tE.regs.__ThisInstrEnc
                                                            s.regs.__ThisInstrEnc)
                                                          (And
                                                            (Eq.{1}
                                                              (ArmFull.Register.SPESampleInFlight.get
                                                                tE.regs)
                                                              Bool.false)
                                                            (Eq.{1} tE.regs.ShouldAdvanceSS
                                                                Bool.true →
                                                              And
                                                                (Eq.{1}
                                                                  (IsaWitness.Std.featureAt tE.regs
                                                                    ArmFull.Feature.FEAT_RME)
                                                                  Bool.false)
                                                                (And
                                                                  (Eq.{1}
                                                                    (IsaWitness.Std.Regime.haveEL
                                                                      tE.regs
                                                                      ArmFull.Functions.EL3)
                                                                    Bool.true)
                                                                  (And
                                                                    (Eq.{1}
                                                                      (ArmFull.Functions._get_SCR_EL3_Type_NS
                                                                        (ArmFull.Register.SCR_EL3.get
                                                                          tE.regs))
                                                                      (BitVec.ofNat (1 : Nat)
                                                                        (1 : Nat)))
                                                                    (And
                                                                      (IsaWitness.Std.Regime.noAArch32Above
                                                                        tE.regs)
                                                                      (And
                                                                        (Eq.{1}
                                                                          (IsaWitness.Std.featureAt
                                                                            tE.regs
                                                                            ArmFull.Feature.FEAT_AA64EL0)
                                                                          Bool.true)
                                                                        (And
                                                                          (Eq.{1} tE.regs.PSTATE.EL
                                                                              ArmFull.Functions.EL2 →
                                                                            Eq.{1}
                                                                              (IsaWitness.Std.SimdAccess.el2At
                                                                                tE.regs)
                                                                              Bool.true)
                                                                          (Eq.{1}
                                                                            (ArmFull.Functions._get_MDSCR_EL1_Type_SS
                                                                              (ArmFull.Register.MDSCR_EL1.get
                                                                                tE.regs))
                                                                            (BitVec.ofNat (1 : Nat)
                                                                              (0 :
                                                                                Nat))))))))))))))))))))))) :=
  @_root_.IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DataAbort
