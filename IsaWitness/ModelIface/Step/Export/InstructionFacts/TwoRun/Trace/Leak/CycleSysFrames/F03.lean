/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0226
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleSysFrames.F03

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem sysFrame_newAccDesc :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (acctype : ArmFull.AccessType),
      @IsaWitness.Std.Kit.Core.SuccessFrame.Preserves (Sail.Error ArmFull.exception)
        IsaWitness.Std.State ArmFull.AccessDescriptor
        (Prod.{0, 0} ArmFull.Regs
          (Prod.{0, 0}
            (@Std.ExtHashMap.{0, 0} Nat
              (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
              (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
            (Prod.{0, 0} (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
              (Prod.{0, 0} Nat (Array.{0} String)))))
        (fun (s : IsaWitness.Std.State) =>
          @Prod.mk.{0, 0} ArmFull.Regs
            (Prod.{0, 0}
              (@Std.ExtHashMap.{0, 0} Nat
                (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
              (Prod.{0, 0}
                (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                (Prod.{0, 0} Nat (Array.{0} String))))
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (@Prod.mk.{0, 0}
              (@Std.ExtHashMap.{0, 0} Nat
                (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
              (Prod.{0, 0}
                (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                (Prod.{0, 0} Nat (Array.{0} String)))
              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Prod.mk.{0, 0}
                (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                (Prod.{0, 0} Nat (Array.{0} String))
                (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Prod.mk.{0, 0} Nat (Array.{0} String)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)))))
        (ArmFull.Functions.NewAccDesc acctype) :=
  @_root_.IsaWitness.Std.Leak.sysFrame_newAccDesc

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03
