/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0047
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0253
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.DataAbortRecord

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.SveV1.MFar
set_option autoImplicit false

theorem dataAbort_handoff_with_far :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (va : BitVec (64 : Nat))
      (fault : ArmFull.FaultRecord) (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Exception.TranslationFaultShape fault →
          Eq.{1} (BEq.beq.{0} fault.access.acctype ArmFull.AccessType.AccessType_IFETCH)
              Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NV2) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_PFAR) Bool.false →
                IsaWitness.Std.Exception.Lead (ArmFull.Functions.AArch64_Abort va fault) s
                  fun (action : ArmFull.SailM Unit) =>
                  Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                    And (Eq.{1} record.exceptype ArmFull.Exception.Exception_DataAbort)
                      (And (Eq.{1} record.pavalid Bool.false)
                        (And (Eq.{1} record.vaddress va)
                          (Eq.{1} action do
                            ArmFull.Functions.take_exception (Option.some.{0} fault)
                            ArmFull.Functions.AArch64_TakeException
                                (IsaWitness.Std.Exception.abortTarget
                                  (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
                                  ((ArmFull.Register.HCR_EL2.get s.regs).getLsbD (27 : Nat))
                                  Bool.false)
                                record s.regs._PC (0 : Int)))) :=
  @_root_.IsaWitness.Std.Exception.dataAbort_handoff_with_far

theorem dataAbort_handoff_with_record :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (va : BitVec (64 : Nat))
      (fault : ArmFull.FaultRecord) (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Exception.TranslationFaultShape fault →
          Eq.{1} (BEq.beq.{0} fault.access.acctype ArmFull.AccessType.AccessType_IFETCH)
              Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_NV2) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_PFAR) Bool.false →
                IsaWitness.Std.Exception.Lead (ArmFull.Functions.AArch64_Abort va fault) s
                  fun (action : ArmFull.SailM Unit) =>
                  Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                    And (Eq.{1} record.exceptype ArmFull.Exception.Exception_DataAbort)
                      (And (Eq.{1} record.pavalid Bool.false)
                        (Eq.{1} action do
                          ArmFull.Functions.take_exception (Option.some.{0} fault)
                          ArmFull.Functions.AArch64_TakeException
                              (IsaWitness.Std.Exception.abortTarget
                                (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
                                ((ArmFull.Register.HCR_EL2.get s.regs).getLsbD (27 : Nat))
                                Bool.false)
                              record s.regs._PC (0 : Int))) :=
  @_root_.IsaWitness.Std.Exception.dataAbort_handoff_with_record

end IsaWitness.ModelIface.Arch.Export.SveV1.MFar
