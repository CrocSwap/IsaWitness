/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0036
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0251
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Undef
set_option autoImplicit false

theorem routed_take_pf :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
            Eq.{1} s.regs.__ThisInstrEnc ArmFull.__InstrEnc.__A64 →
              ∀ (el : BitVec (2 : Nat)),
                Or (Eq.{1} el ArmFull.Functions.EL1)
                    (Or (Eq.{1} el ArmFull.Functions.EL2) (Eq.{1} el ArmFull.Functions.EL3)) →
                  (Eq.{1} el ArmFull.Functions.EL2 →
                      Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s)) Bool.true) →
                    ∀ {m : ArmFull.SailM Unit} {kind : ArmFull.Exception},
                      IsaWitness.Std.Exception.EntryReportKind kind →
                        (IsaWitness.ModelIface.Lead m s fun (next : ArmFull.SailM Unit) =>
                            Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                              And (Eq.{1} rec.exceptype kind)
                                (And (Eq.{1} rec.pavalid Bool.false)
                                  (Eq.{1} next
                                    (ArmFull.Functions.AArch64_TakeException el rec s.regs._PC
                                      (0 : Int))))) →
                          Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
                            Exists.{1} fun (entry : IsaWitness.Std.State) =>
                              Exists.{1} fun (t : IsaWitness.Std.State) =>
                                And (IsaWitness.Std.Exception.Drive.Same s entry)
                                  (And (IsaWitness.Std.Exception.Iesb.EntryCtx el entry)
                                    (And (IsaWitness.Std.Exception.CatchQuiet entry)
                                      (And
                                        (Eq.{1}
                                          (ArmFull.Functions.AArch64_TakeException el rec
                                            s.regs._PC (0 : Int) entry)
                                          (EStateM.Result.error.{0}
                                            (Sail.Error.User
                                              (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                            t))
                                        (And
                                          (Eq.{1} (m s)
                                            (EStateM.Result.error.{0}
                                              (Sail.Error.User
                                                (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                              t))
                                          (And (Eq.{1} t.regs.PSTATE.EL el)
                                            (And
                                              (IsaWitness.Std.Exception.Iesb.Receipt
                                                IsaWitness.Std.Exception.Iesb.entrySub el rec
                                                s.regs._PC (0 : Int) entry t)
                                              (And
                                                (Eq.{1}
                                                  (ArmFull.Register.SPESampleInFlight.get t.regs)
                                                  Bool.false)
                                                (Eq.{1} t.regs.ShouldAdvanceSS Bool.true →
                                                  And
                                                    (Eq.{1}
                                                      (IsaWitness.Std.featureAt t.regs
                                                        ArmFull.Feature.FEAT_RME)
                                                      Bool.false)
                                                    (And
                                                      (Eq.{1}
                                                        (IsaWitness.Std.Regime.haveEL t.regs
                                                          ArmFull.Functions.EL3)
                                                        Bool.true)
                                                      (And
                                                        (Eq.{1}
                                                          (ArmFull.Functions._get_SCR_EL3_Type_NS
                                                            (ArmFull.Register.SCR_EL3.get t.regs))
                                                          (BitVec.ofNat (1 : Nat) (1 : Nat)))
                                                        (And
                                                          (IsaWitness.Std.Regime.noAArch32Above
                                                            t.regs)
                                                          (And
                                                            (Eq.{1}
                                                              (IsaWitness.Std.featureAt t.regs
                                                                ArmFull.Feature.FEAT_AA64EL0)
                                                              Bool.true)
                                                            (And
                                                              (Eq.{1} t.regs.PSTATE.EL
                                                                  ArmFull.Functions.EL2 →
                                                                Eq.{1}
                                                                  (IsaWitness.Std.SimdAccess.el2At
                                                                    t.regs)
                                                                  Bool.true)
                                                              (Eq.{1}
                                                                (ArmFull.Functions._get_MDSCR_EL1_Type_SS
                                                                  (ArmFull.Register.MDSCR_EL1.get
                                                                    t.regs))
                                                                (BitVec.ofNat (1 : Nat)
                                                                  (0 : Nat)))))))))))))))) :=
  @_root_.IsaWitness.ModelIface.Step.S3Undef.routed_take_pf

theorem undef_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        Exists.{1} fun (entry : IsaWitness.Std.State) =>
          Exists.{1} fun (rec : ArmFull.ExceptionRecord) =>
            And (IsaWitness.Std.Exception.Drive.Same s entry)
              (And (Eq.{1} rec.exceptype ArmFull.Exception.Exception_Uncategorized)
                (And (Eq.{1} rec.pavalid Bool.false)
                  (Eq.{1} (ArmFull.Functions.AArch64_UndefinedFault Unit.unit s)
                    (ArmFull.Functions.AArch64_TakeException
                      (IsaWitness.Std.Exception.undefTarget
                        (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
                        ((ArmFull.Register.HCR_EL2.get s.regs).getLsbD (27 : Nat)))
                      rec s.regs._PC (0 : Int) entry)))) :=
  @_root_.IsaWitness.ModelIface.Step.S3Undef.undef_handoff

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Undef
