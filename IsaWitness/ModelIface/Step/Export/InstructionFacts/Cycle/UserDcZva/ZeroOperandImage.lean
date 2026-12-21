/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0236
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1139
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.UserDcZva.ZeroDataImageDefs
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroOperandImage

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandImage
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem dcZva_block_of_scope :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
      {sX s t : IsaWitness.Std.State}
      (el op0 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (op1 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
      (crn : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (op2 : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
      (crm : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (x : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))),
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
            @Eq.{1} Bool
                (IsaWitness.Std.featureAt
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                  ArmFull.Feature.FEAT_MTE2)
                Bool.false →
              @Eq.{1} Bool
                  (IsaWitness.Std.featureAt
                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                    ArmFull.Feature.FEAT_TME)
                  Bool.false →
                (∀
                    (u :
                      @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull),
                    @Eq.{1} ArmFull.Regs
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          u)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          s) →
                      @Eq.{1}
                          (@Std.ExtHashMap.{0, 0} Nat
                            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                            (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            u)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s) →
                        @Eq.{1} Unit
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull u)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull s) →
                          @Exists.{1} ArmFull.AccessDescriptor
                            fun (acc : ArmFull.AccessDescriptor) =>
                            @Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (u1 :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    ArmFull.AccessDescriptor)
                                  (ArmFull.Functions.CreateAccDescDCZero Bool.false Bool.true u)
                                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    ArmFull.AccessDescriptor acc u1))
                                (And
                                  (@Eq.{1} ArmFull.Regs
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u1)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u))
                                  (And
                                    (@Eq.{1}
                                      (@Std.ExtHashMap.{0, 0} Nat
                                        (BitVec
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))
                                        (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                        instHashableNat)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u1)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u))
                                    (@Eq.{1} Unit
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u1)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u))))) →
                  (∀
                      (u u1 :
                        @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                      (acc : ArmFull.AccessDescriptor),
                      @Eq.{1} ArmFull.Regs
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            u)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s) →
                        @Eq.{1}
                            (@Std.ExtHashMap.{0, 0} Nat
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                              (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull u)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull s) →
                          @Eq.{1} Unit
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull u)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull s) →
                            @Eq.{1} ArmFull.Regs
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull u1)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull u) →
                              @Eq.{1}
                                  (@Std.ExtHashMap.{0, 0} Nat
                                    (BitVec
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                    instHashableNat)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull u1)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull u) →
                                @Eq.{1} Unit
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u1)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u) →
                                  @Eq.{1}
                                      (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull)
                                        ArmFull.AccessDescriptor)
                                      (ArmFull.Functions.CreateAccDescDCZero Bool.false Bool.true
                                        u)
                                      (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull)
                                        ArmFull.AccessDescriptor acc u1) →
                                    @Exists.{1} IsaWitness.Std.Translate.Cfg
                                      fun (c : IsaWitness.Std.Translate.Cfg) =>
                                      And
                                        (IsaWitness.Std.Translate.Proof.DcScope u1
                                          (@ArmFull.Functions.Align_bits
                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                              (instOfNatNat (nat_lit 64)))
                                            (IsaWitness.Std.Forms.AddSubShift.rd64 x
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull s))
                                            (@Nat.cast.{0} Int instNatCastInt
                                              (IsaWitness.ModelIface.Step.S3Zva.zvaSizeS
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull u1))))
                                          acc c)
                                        (IsaWitness.Std.Translate.Proof.DcScope
                                          (IsaWitness.Std.bumpState
                                            (@OfNat.ofNat.{0} Nat (nat_lit 1677)
                                              (instOfNatNat (nat_lit 1677)))
                                            u1)
                                          (@ArmFull.Functions.Align_bits
                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                              (instOfNatNat (nat_lit 64)))
                                            (IsaWitness.Std.Forms.AddSubShift.rd64 x
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull s))
                                            (@Nat.cast.{0} Int instNatCastInt
                                              (IsaWitness.ModelIface.Step.S3Zva.zvaSizeS
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull u1))))
                                          acc c)) →
                    (∀
                        (va :
                          BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (f : ArmFull.FaultRecord)
                        (u1 u2 :
                          @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            ArmFull.instArch_armFull),
                        @Ne.{1}
                          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                            Unit)
                          (ArmFull.Functions.AArch64_Abort va f u1)
                          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                            Unit Unit.unit u2)) →
                      (∀
                          (u u1 :
                            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                          (acc : ArmFull.AccessDescriptor) (ad : ArmFull.AddressDescriptor)
                          (u2 : IsaWitness.Std.State),
                          @Eq.{1} ArmFull.Regs
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull u)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull s) →
                            @Eq.{1}
                                (@Std.ExtHashMap.{0, 0} Nat
                                  (BitVec
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                  instHashableNat)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull u)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull s) →
                              @Eq.{1} Unit
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull u)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull s) →
                                @Eq.{1} ArmFull.Regs
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u1)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u) →
                                  @Eq.{1}
                                      (@Std.ExtHashMap.{0, 0} Nat
                                        (BitVec
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))
                                        (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                        instHashableNat)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u1)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u) →
                                    @Eq.{1} Unit
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull u1)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull u) →
                                      @Eq.{1}
                                          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull)
                                            ArmFull.AccessDescriptor)
                                          (ArmFull.Functions.CreateAccDescDCZero Bool.false
                                            Bool.true u)
                                          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull)
                                            ArmFull.AccessDescriptor acc u1) →
                                        @Eq.{1}
                                            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull)
                                              ArmFull.AddressDescriptor)
                                            (ArmFull.Functions.AArch64_TranslateAddress
                                              (@ArmFull.Functions.Align_bits
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64)))
                                                (IsaWitness.Std.Forms.AddSubShift.rd64 x
                                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                    ArmFull.Regs
                                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                    ArmFull.instArch_armFull s))
                                                (@Nat.cast.{0} Int instNatCastInt
                                                  (IsaWitness.ModelIface.Step.S3Zva.zvaSizeS
                                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                      ArmFull.Regs
                                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                      ArmFull.instArch_armFull u1))))
                                              acc Bool.true
                                              (@Nat.cast.{0} Int instNatCastInt
                                                (IsaWitness.ModelIface.Step.S3Zva.zvaSizeS
                                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                    ArmFull.Regs
                                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                    ArmFull.instArch_armFull u1)))
                                              (IsaWitness.Std.bumpState
                                                (@OfNat.ofNat.{0} Nat (nat_lit 1677)
                                                  (instOfNatNat (nat_lit 1677)))
                                                u1))
                                            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull)
                                              ArmFull.AddressDescriptor ad u2) →
                                          @Eq.{1} Bool (ArmFull.Functions.IsFault ad) Bool.false →
                                            ∀ (i : Nat),
                                              @LT.lt.{0} Nat instLTNat i
                                                  (IsaWitness.ModelIface.Step.S3Zva.zvaSizeS
                                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                      ArmFull.Regs
                                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                      ArmFull.instArch_armFull u1)) →
                                                IsaWitness.ModelIface.Step.S3Zva.ZvaByteOKS sX
                                                  (@HAdd.hAdd.{0, 0, 0}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                        (instOfNatNat (nat_lit 56))))
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                        (instOfNatNat (nat_lit 56))))
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                        (instOfNatNat (nat_lit 56))))
                                                    (@instHAdd.{0}
                                                      (BitVec
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                          (instOfNatNat (nat_lit 56))))
                                                      (@BitVec.instAdd
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                          (instOfNatNat (nat_lit 56)))))
                                                    ad.paddress.address
                                                    (BitVec.ofNat
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                        (instOfNatNat (nat_lit 56)))
                                                      i))) →
                        @Eq.{1}
                            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              Unit)
                            (ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn
                              op2 crm
                              (@Nat.cast.{0} Int instNatCastInt
                                (@BitVec.toNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) x))
                              s)
                            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              Unit Unit.unit t) →
                          @Exists.{1} IsaWitness.Std.State fun (u1 : IsaWitness.Std.State) =>
                            @Exists.{1} ArmFull.AccessDescriptor
                              fun (acc : ArmFull.AccessDescriptor) =>
                              And
                                (@Eq.{1} ArmFull.Regs
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull u1)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull s))
                                (And
                                  (@Eq.{1}
                                    (@Std.ExtHashMap.{0, 0} Nat
                                      (BitVec
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8))))
                                      (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                      instHashableNat)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u1)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s))
                                  (And
                                    (@Eq.{1} Unit
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull u1)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull s))
                                    (IsaWitness.Std.Leak.ZeroBlockImage u1 t
                                      (IsaWitness.Std.Forms.AddSubShift.rd64 x
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s))
                                      acc))) :=
  @_root_.IsaWitness.Std.Leak.dcZva_block_of_scope

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandImage
