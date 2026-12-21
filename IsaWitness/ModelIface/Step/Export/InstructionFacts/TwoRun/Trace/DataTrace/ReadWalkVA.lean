/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0882
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadWalkVA
set_option autoImplicit false

theorem translateAddress_vaddress :
    ∀ (va : BitVec (64 : Nat)) (acc : ArmFull.AccessDescriptor) (aligned : Bool) (size : Int)
      (s t : IsaWitness.Std.State) (ad : ArmFull.AddressDescriptor),
      Eq.{1} (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size s)
          (EStateM.Result.ok.{0} ad t) →
        Eq.{1} ad.vaddress va :=
  @_root_.IsaWitness.Std.Leak.TypedMem.translateAddress_vaddress

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadWalkVA
