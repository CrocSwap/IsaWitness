/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M1197
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedAbort.Input
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Read

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Read
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem readFault :
    ∀ {z : IsaWitness.Std.State},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit)
          (ArmFull.Functions.AArch64_Abort IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.va
            IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.desc.fault
            IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.pre)
          (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit
            (@Sail.Error.User ArmFull.exception (ArmFull.exception.Error_ExceptionTaken Unit.unit))
            z) →
        @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            (BitVec
              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
          (ArmFull.Functions.Mem_read IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.va
            (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.acc
            IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.u)
          (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            (BitVec
              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
            (@Sail.Error.User ArmFull.exception (ArmFull.exception.Error_ExceptionTaken Unit.unit))
            z) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.readFault

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Read
