/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0246
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.TakeException
set_option autoImplicit false

theorem takeException_btt_a64 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (el : BitVec (2 : Nat))
      (rec : ArmFull.ExceptionRecord) (ret : BitVec (64 : Nat)) (off : Int)
      (s : IsaWitness.Std.State),
      IsaWitness.Std.UserView.BttNotReset s.regs →
        Eq.{1} s.regs.PSTATE.nRW (BitVec.ofNat (1 : Nat) (0 : Nat)) →
          IsaWitness.Std.UserView.KeepsBtt (ArmFull.Functions.AArch64_TakeException el rec ret off)
            s :=
  @_root_.IsaWitness.Std.UserView.Decode.takeException_btt_a64

theorem takeException_user_eq :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (el : BitVec (2 : Nat))
      (rec : ArmFull.ExceptionRecord) (ret : BitVec (64 : Nat)) (off : Int)
      (s : IsaWitness.Std.State) (e : ArmFull.exception) (t : IsaWitness.Std.State),
      IsaWitness.Std.UserView.BttNotReset s.regs →
        Eq.{1} s.regs.PSTATE.nRW (BitVec.ofNat (1 : Nat) (0 : Nat)) →
          Eq.{1} (ArmFull.Functions.AArch64_TakeException el rec ret off s)
              (EStateM.Result.error.{0} (Sail.Error.User e) t) →
            And (Eq.{1} e (ArmFull.exception.Error_ExceptionTaken Unit.unit))
              (IsaWitness.Std.UserView.BttNotReset t.regs) :=
  @_root_.IsaWitness.Std.UserView.Decode.takeException_user_eq

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.TakeException
