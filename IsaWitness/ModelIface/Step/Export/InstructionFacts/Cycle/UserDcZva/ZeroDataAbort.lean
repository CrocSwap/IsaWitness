/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1095
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroDataAbort

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDataAbort
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem zero_data_abort_of_walk :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s u t : IsaWitness.Std.State}
      {va regval : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {size : Int} {ad : ArmFull.AddressDescriptor},
      @Eq.{1} Bool
          (IsaWitness.Std.featureAt
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            ArmFull.Feature.FEAT_MTE2)
          Bool.false →
        @Eq.{1}
            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              ArmFull.AddressDescriptor)
            (ArmFull.Functions.AArch64_TranslateAddress va acc Bool.true size
              (IsaWitness.Std.bumpState
                (@OfNat.ofNat.{0} Nat (nat_lit 1677) (instOfNatNat (nat_lit 1677))) s))
            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
              ArmFull.AddressDescriptor ad u) →
          @Eq.{1} Bool (ArmFull.Functions.IsFault ad) Bool.true →
            @Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit)
                (ArmFull.Functions.AArch64_Abort
                  (@ite.{1}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@Eq.{1} Bool
                      (@BEq.beq.{0} ArmFull.Fault ArmFull.instBEqFault ad.fault.statuscode
                        ArmFull.Fault.Fault_Debug)
                      Bool.true)
                    (instDecidableEqBool
                      (@BEq.beq.{0} ArmFull.Fault ArmFull.instBEqFault ad.fault.statuscode
                        ArmFull.Fault.Fault_Debug)
                      Bool.true)
                    va regval)
                  ad.fault u)
                (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit
                  (@Sail.Error.User ArmFull.exception
                    (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                  t) →
              @Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit)
                (ArmFull.Functions.AArch64_DataMemZero regval va acc size s)
                (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit
                  (@Sail.Error.User ArmFull.exception
                    (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                  t) :=
  @_root_.IsaWitness.Std.Leak.zero_data_abort_of_walk

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDataAbort
