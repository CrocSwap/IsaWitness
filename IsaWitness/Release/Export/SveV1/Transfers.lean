/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.BI
public import IsaWitness.ModelIface.Step.Export.InstructionData.DataVA

public section
namespace IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Model IsaWitness.Std.Leak
set_option autoImplicit false

/-- Byte suppliers for the immediate forms in a selected instruction. -/
structure Transfers : Prop where
  load : LoadFactsBI dataVATraceV3
  store : StoreFactsBI dataVATraceV3
  readFault : LoadTraceFactsBI dataVATraceV3
  writeFault : StoreTraceFactsBI dataVATraceV3

end IsaWitness.Std.SveV1.Libc
