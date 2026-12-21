/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0246
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.S3EntryLivenessSveSme

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3EntryLivenessSveSme
set_option autoImplicit false

theorem takeException_el0_taken_sveSme :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (el : BitVec (2 : Nat))
      (rec : ArmFull.ExceptionRecord) (ret : BitVec (64 : Nat)) (off : Int)
      (s : IsaWitness.Std.State),
      IsaWitness.Std.Exception.Iesb.EntryCtx el s →
        IsaWitness.Std.Exception.CatchQuiet s →
          Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
            IsaWitness.Std.Exception.EntryLivenessConfig s.regs →
              Ne.{1} s.regs.__ThisInstrEnc ArmFull.__InstrEnc.__T16 →
                Or (Eq.{1} rec.exceptype ArmFull.Exception.Exception_SVEAccessTrap)
                    (Or (Eq.{1} rec.exceptype ArmFull.Exception.Exception_SMEAccessTrap)
                      (Eq.{1} rec.exceptype ArmFull.Exception.Exception_LDST64BTrap)) →
                  Eq.{1} rec.pavalid Bool.false →
                    Exists.{1}
                      fun
                        (t :
                          Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                      Eq.{1} (ArmFull.Functions.AArch64_TakeException el rec ret off s)
                        (EStateM.Result.error.{0}
                          (Sail.Error.User (ArmFull.exception.Error_ExceptionTaken Unit.unit)) t) :=
  @_root_.IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3EntryLivenessSveSme
