/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.ReadinessCycle
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem word_of_reach :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s f x : IsaWitness.Std.State}
      {d :
        Prod.{0, 0} ArmFull.__InstrEnc
          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))}
      {w : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))},
      @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                s).PSTATE.nRW
          (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
        IsaWitness.Std.UserView.BttNotReset
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
          IsaWitness.Std.Debug.Off s →
            IsaWitness.Std.EdesrZero
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
              IsaWitness.Std.Cycle.ReachExec s f x d w →
                @Eq.{1}
                  (Option.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))))
                  (IsaWitness.Std.Exception.SvcDecode.cycleA64Word s)
                  (@Option.some.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 32) (instOfNatNat (nat_lit 32)))) w) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.Internal.UserObserved.word_of_reach

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved
