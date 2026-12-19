/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedWriteTrace

/-! The concrete GB10 run and physical frame are independent of typed VA trace coverage. -/
namespace IsaWitness.ModelIface.Step.Export.UserMappedStore
public section
export IsaWitness.ModelIface.Step.Leak.L3A.Mapped (
  MappedWriteSteps mapped_write_bytes
  mapped_run mapped_frame MappedWriteBytes store_done_cut_sat
)
end
end IsaWitness.ModelIface.Step.Export.UserMappedStore
