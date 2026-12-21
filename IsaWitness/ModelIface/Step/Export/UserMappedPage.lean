/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedCore
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope

public section
namespace IsaWitness.ModelIface.Step.Export.UserMappedPage
export IsaWitness.ModelIface.Step.Leak.L3A.Mapped
  (start config lookup start_get start_mem storeAcc memory okAt)
end IsaWitness.ModelIface.Step.Export.UserMappedPage
end
