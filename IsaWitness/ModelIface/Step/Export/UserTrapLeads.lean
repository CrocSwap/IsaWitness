/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacEntry
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WrapRead
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WrapWrite

/-! How pointer authentication and system register accesses reach their exception, for proofs in Release. -/

namespace IsaWitness.ModelIface.Step.Export.UserTrapLeads
public section
export IsaWitness.Std.UserView.Decode (pacTrap_handoff pacFail_handoff)
end
end IsaWitness.ModelIface.Step.Export.UserTrapLeads
