/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M1124
public import ArmFull.Fn.M1139
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroOperandPrefix

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandPrefix
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem zeroOps_prefix :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      (el op0 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (op1 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
      (crn : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (op2 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
      (crm : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (x : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))
      (s t : IsaWitness.Std.State),
      @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                s).PSTATE.EL
          ArmFull.Functions.EL0 →
        IsaWitness.Std.Regime.noAArch32Above
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
          @Eq.{1} Bool
              (IsaWitness.Std.featureAt
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                ArmFull.Feature.FEAT_AA64EL0)
              Bool.true →
            @Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit)
                (ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm
                  (@Nat.cast.{0} Int instNatCastInt
                    (@BitVec.toNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
                      x))
                  s)
                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  Unit Unit.unit t) →
              @Exists.{1}
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                fun
                  (u :
                    @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull) =>
                @Exists.{1}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  fun
                    (v : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) =>
                  And
                    (@Eq.{1} ArmFull.Regs
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull u)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
                    (And
                      (@Eq.{1}
                        (@Std.ExtHashMap.{0, 0} Nat
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          u)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          s))
                      (And
                        (@Eq.{1}
                          (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            u)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s))
                        (And
                          (@Eq.{1} Unit
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull u)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull s))
                          (@Eq.{1}
                            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              Unit)
                            (ArmFull.Functions.AArch64_MemZero v ArmFull.CacheType.CacheType_Data
                              u)
                            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              Unit Unit.unit t))))) :=
  @_root_.IsaWitness.Std.Leak.zeroOps_prefix

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandPrefix
