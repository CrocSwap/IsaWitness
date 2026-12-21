/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0240
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.S3Pac.StripDefs
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Strip

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Pac.Strip
set_option autoImplicit false

theorem strip_returns :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
      (addr : BitVec (64 : Nat)) (data : Bool) (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        IsaWitness.Std.Regime.noAArch32Above s.regs →
          IsaWitness.Std.SecurityEncodingValid s.regs →
            IsaWitness.Std.UserView.NonSecureCycle s.regs →
              Eq.{1}
                  (Option.isSome.{0}
                    (IsaWitness.Std.Translate.cfgAt s
                      (Sail.BitVec.replicateBits (IsaWitness.ModelIface.Step.S3Pac.stripHalf addr)
                        (64 : Nat))))
                  Bool.true →
                Exists.{1} fun (v : BitVec (64 : Nat)) =>
                  Exists.{1}
                    fun
                      (t :
                        Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                    Eq.{1} (ArmFull.Functions.Strip addr data s) (EStateM.Result.ok.{0} v t) :=
  @_root_.IsaWitness.ModelIface.Step.S3Pac.strip_returns

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Pac.Strip
