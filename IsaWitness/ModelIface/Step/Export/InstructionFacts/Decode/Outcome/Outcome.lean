/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1554
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Outcome.OutcomeDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.AbstractReal
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Outcome.Outcome
set_option autoImplicit false

theorem decodeExecute_eq_of_noSee :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {real : Type} [inst : Sail.SailReal real]
      (word : BitVec (32 : Nat)) (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Off s →
        IsaWitness.Std.UserView.Decode.NoSee
            (ArmFull.Functions.__DecodeA64 (Nat.cast.{0} s.regs._PC.toNat) word s) →
          Eq.{1} (ArmFull.Functions.__DecodeExecute ArmFull.__InstrEnc.__A64 word s)
            (ArmFull.Functions.__DecodeA64 (Nat.cast.{0} s.regs._PC.toNat) word s) :=
  @_root_.IsaWitness.Std.UserView.Decode.decodeExecute_eq_of_noSee

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Outcome.Outcome
