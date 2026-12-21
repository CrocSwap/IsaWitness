/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0246
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryLiveness
set_option autoImplicit false

theorem entryLivenessKind_iff :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (kind : ArmFull.Exception),
      Iff (IsaWitness.Std.Exception.EntryLivenessKind kind)
        (Or
          (Or (Eq.{1} kind ArmFull.Exception.Exception_SupervisorCall)
            (Or (Eq.{1} kind ArmFull.Exception.Exception_Uncategorized)
              (Or (Eq.{1} kind ArmFull.Exception.Exception_InstructionAbort)
                (Or (Eq.{1} kind ArmFull.Exception.Exception_SError)
                  (Or (Eq.{1} kind ArmFull.Exception.Exception_BranchTarget)
                    (Or (Eq.{1} kind ArmFull.Exception.Exception_DataAbort)
                      (Or (Eq.{1} kind ArmFull.Exception.Exception_SPAlignment)
                        (Or (Eq.{1} kind ArmFull.Exception.Exception_AdvSIMDFPAccessTrap)
                          (Or (Eq.{1} kind ArmFull.Exception.Exception_FPTrappedException)
                            (Or (Eq.{1} kind ArmFull.Exception.Exception_SoftwareBreakpoint)
                              (Or (Eq.{1} kind ArmFull.Exception.Exception_PACFail)
                                (Or (Eq.{1} kind ArmFull.Exception.Exception_PACTrap)
                                  (Or (Eq.{1} kind ArmFull.Exception.Exception_SystemRegisterTrap)
                                    (Eq.{1} kind ArmFull.Exception.Exception_WFxTrap))))))))))))))
          (Or (Eq.{1} kind ArmFull.Exception.Exception_IRQ)
            (Eq.{1} kind ArmFull.Exception.Exception_FIQ))) :=
  @_root_.IsaWitness.Std.Exception.entryLivenessKind_iff

theorem takeException_el0_taken :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (el : BitVec (2 : Nat))
      (rec : ArmFull.ExceptionRecord) (ret : BitVec (64 : Nat)) (off : Int)
      (s : IsaWitness.Std.State),
      IsaWitness.Std.Exception.Iesb.EntryCtx el s →
        IsaWitness.Std.Exception.CatchQuiet s →
          Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
            IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
              IsaWitness.Std.Exception.EntryLivenessRecord s.regs rec →
                Exists.{1}
                  fun
                    (t :
                      Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                  Eq.{1} (ArmFull.Functions.AArch64_TakeException el rec ret off s)
                    (EStateM.Result.error.{0}
                      (Sail.Error.User (ArmFull.exception.Error_ExceptionTaken Unit.unit)) t) :=
  @_root_.IsaWitness.Std.Exception.takeException_el0_taken

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryLiveness
