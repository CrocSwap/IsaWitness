/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Input
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap

public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Exception
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false

theorem translated : AArch64_TranslateAddress va acc true 1 cut = .ok desc pre := by
  have h : returned = true := by decide +kernel
  change response = _
  unfold returned at h
  unfold desc pre
  generalize response = r at h ⊢
  cases r with
  | ok => rfl
  | error => cases h

end IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
end
