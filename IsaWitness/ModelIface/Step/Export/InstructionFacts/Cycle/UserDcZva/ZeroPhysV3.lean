/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0169
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.UserDcZva.ZeroPhysV3Defs
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
public import Sail.IntRange
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem physMemWrite_dcZeroV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (ad : ArmFull.AddressDescriptor)
      (acc : ArmFull.AccessDescriptor)
      (v :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
            (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))),
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ (s t : IsaWitness.Std.State) (ret : ArmFull.PhysMemRetStatus),
          @Eq.{1}
              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                ArmFull.PhysMemRetStatus)
              (ArmFull.Functions.PhysMemWrite ad
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) acc
                (@Option.none.{0} ArmFull.TranslationInfo) v s)
              (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                ArmFull.PhysMemRetStatus ret t) →
            And
              (@Eq.{1} ArmFull.Regs
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull t)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
              (And (IsaWitness.Std.Leak.EventsPrefixZva s t)
                (And
                  (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                    (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                    (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))
                  (IsaWitness.Std.Leak.NoSveDataZva s t))) :=
  @_root_.IsaWitness.Std.Leak.physMemWrite_dcZeroV3

theorem dz_forInV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {β : Type} (range : IntRange) (init : β)
      (body : Int → β → ArmFull.SailM (ForInStep.{0} β)) (R : ArmFull.Regs),
      (∀ (i : Int) (b : β)
          (s :
            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
          (r : ForInStep.{0} β)
          (t :
            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull),
          @Eq.{1} ArmFull.Regs
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              R →
            @Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  (ForInStep.{0} β))
                (body i b s)
                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  (ForInStep.{0} β) r t) →
              And
                (@Eq.{1} ArmFull.Regs
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull t)
                  R)
                (And (IsaWitness.Std.Leak.EventsPrefixZva s t)
                  (And
                    (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                      (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                      (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))
                    (IsaWitness.Std.Leak.NoSveDataZva s t)))) →
        ∀
          (s :
            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
          (b' : β)
          (t :
            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull),
          @Eq.{1} ArmFull.Regs
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              R →
            @Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  β)
                (@ForIn.forIn.{0, 0, 0, 0} ArmFull.SailM IntRange Int
                  (@instForInOfForIn'.{0, 0, 0, 0} ArmFull.SailM IntRange Int
                    (@inferInstance.{1} (Membership.{0, 0} Int IntRange) IntRange.instMemIntRange)
                    (@IntRange.instForIn'IntInferInstanceMembershipOfMonad.{0, 0} ArmFull.SailM
                      (@EStateM.instMonad.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                          ArmFull.instArch_armFull))))
                  β range init body s)
                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  β b' t) →
              And
                (@Eq.{1} ArmFull.Regs
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull t)
                  R)
                (And (IsaWitness.Std.Leak.EventsPrefixZva s t)
                  (And
                    (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                      (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                      (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))
                    (IsaWitness.Std.Leak.NoSveDataZva s t))) :=
  @_root_.IsaWitness.Std.Leak.dz_forInV3

theorem eventsPrefixZva_trans :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s m t : IsaWitness.Std.State},
      IsaWitness.Std.Leak.EventsPrefixZva s m →
        IsaWitness.Std.Leak.EventsPrefixZva m t → IsaWitness.Std.Leak.EventsPrefixZva s t :=
  @_root_.IsaWitness.Std.Leak.EventsPrefixZva.trans

theorem eventsPrefixZva_of_eq :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      @Eq.{1} (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull t)
          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
        IsaWitness.Std.Leak.EventsPrefixZva s t :=
  @_root_.IsaWitness.Std.Leak.EventsPrefixZva.of_eq

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3
